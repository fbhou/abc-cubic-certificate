/-! Executable part of the intermediate-height certificate.
Heights use units of 1/2048 of a bit. Each local coefficient of a row
occupies a 24-bit field with bias 2^23. The packing is verified against
the proved estimates in the application. -/
namespace ABC3.Sieve

def scale : Nat := 2048

inductive Side
  | a | b | c
  deriving DecidableEq, Repr, Inhabited

def select {α : Type} (j : Side) (x y z : α) : α :=
  match j with | .a => x | .b => y | .c => z

structure Key where
  p : Nat
  lo : Nat
  deriving DecidableEq, Repr, Inhabited

def Key.hi (k : Key) : Nat := if k.p=2 then k.lo else k.lo+1

structure Mark where
  key : Key
  side : Side
  l : Nat
  h : Nat
  deriving DecidableEq, Repr, Inhabited

structure Coeff where
  two : Nat
  three : Nat
  rest : Nat

def Coeff.read (c : Coeff) (p m : Nat) : Int :=
  let x := if p=2 then c.two else if p=3 then c.three else c.rest
  ((x >>> ((min m 120-1)*24))%16777216 : Nat) - (8388608:Int)

structure Row where
  d : Int
  a : Coeff
  b : Coeff
  c : Coeff

def Row.get (r : Row) (j : Side) (p m : Nat) : Int :=
  (select j r.a r.b r.c).read p m

structure Ticket where
  id : Nat
  r : Nat
  w : Nat
  a : Int
  b : Int
  c : Int
  two : Int
  three : Int
  deriving Repr

def Ticket.sl (d : Ticket) (j : Side) := select j d.a d.b d.c

def Ticket.base (d : Ticket) (p : Nat) :=
  if p=2 then d.two else if p=3 then d.three else 0

def Ticket.rate (d : Ticket) (row : Row) (j : Side) (p m : Nat) :=
  row.get j p m + d.w - d.sl j*m

/-- Inclusive minimum over l,...,l+n. -/
def bottom (f : Nat → Int) (l : Nat) : Nat → Int
  | 0 => f l
  | n+1 => min (bottom f l n) (f (l+n+1))

def Ticket.minAt (d : Ticket) (row : Row) (j : Side) (p l h : Nat) :=
  bottom (d.rate row j p) l (h-l)

def Ticket.valid (d : Ticket) (row : Row) :=
  decide (d.three ≤ 0) &&
    [Side.a,.b,.c].all fun j =>
      [2,3,5].all fun p => decide (d.base p ≤ d.minAt row j p 1 d.r)

def down (v : Int) (l h : Nat) : Int := if 0≤v then v*l else v*h
def up (v : Int) (l h : Nat) : Int := if 0≤v then v*h else v*l

def Ticket.extra (d : Ticket) (r : Row) (s : Mark) :=
  down (d.minAt r s.side s.key.p s.l s.h - d.base s.key.p) s.key.lo s.key.hi

def Ticket.fixed (d : Ticket) (r : Row) (xs : List Mark) :=
  d.two*scale + d.three*3247 + (xs.map (d.extra r)).sum

structure Sector where
  left : Nat
  right : Nat
  al : Nat
  ah : Nat
  bl : Nat
  bh : Nat
  fee : Nat → Int

def Sector.minimum (z : Sector) (j : Side) := select j z.al z.bl 0

structure Prices where
  count : Nat
  data : Nat → Ticket
  rows : Nat → Row

def Prices.valid (P : Prices) (i : Nat) :=
  let d := P.data i
  d.valid (P.rows d.id)

def mass (xs : List Mark) (j : Side) :=
  (xs.map fun a => if a.side=j then a.key.lo*a.l else 0).sum

def roots (xs : List Mark) := (xs.map (fun a => a.key.lo)).sum

def divisor (xs : List Mark) (j : Side) :=
  (xs.map fun a => if a.side=j then a.key.p^a.l else 1).prod

structure State where
  r : Nat
  stage : Nat
  limit : Nat
  l : Nat
  h : Nat
  xs : List Mark
  deriving DecidableEq, Repr

def State.minHeight (s : State) (z : Sector) :=
  max (max (3 * roots s.xs) (mass s.xs .a+z.al))
      (max (mass s.xs .b+z.bl) (mass s.xs .c))

def State.tighten (s : State) (z : Sector) :=
  { s with l := max s.l (s.minHeight z) }

structure Line where
  slope : Int
  cap : Int
  deriving Repr

def Line.floor (d : Line) (s : State) := down d.slope s.l s.h

/-- Before estimating the size of the first leg, the necessary inequality
is slope * H + (3*d.a) * log₂ a ≤ cap with all heights scaled. -/
def Ticket.basic (d : Ticket) (r : Row) (z : Sector) (s : State) : Line :=
  ⟨3*(d.b+d.c-r.d)-(d.w:Int),
    3*(z.fee d.id*scale+up d.b z.bl z.bh-d.fixed r s.xs)⟩

def Ticket.line (d : Ticket) (r : Row) (z : Sector) (s : State) (own : Bool) : Line :=
  let v := d.basic r z s
  if own then ⟨v.slope,v.cap-3*d.a*mass s.xs .a⟩
  else ⟨v.slope+3*d.a,v.cap+3*up d.a z.al z.ah⟩

end ABC3.Sieve
