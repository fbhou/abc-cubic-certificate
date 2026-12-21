import ABC3.SievePrices
import ABC3.SieveArith

namespace ABC3.Sieve

/-- The low bit selects the independent lower bound on a. Codes 0 and 1
are reserved for a test requiring no row. -/
def index (n : Nat) := n/2-1
def useA (n : Nat) := n%2==1

def useLine (P : Prices) (s : State) (n : Nat) :=
  let d := P.data (index n)
  decide (1<n ∧ index n<P.count ∧ s.r≤d.r ∧ (useA n=true → 0≤d.a))

def fetch (P : Prices) (z : Sector) (s : State) (n : Nat) :=
  let d := P.data (index n)
  d.line (P.rows d.id) z s (useA n)

def dismiss (P : Prices) (z : Sector) (s : State) (n : Nat) :=
  let f := fetch P z s n
  decide (s.h<s.l) || (useLine P s n && decide (f.cap < f.floor s))

def trim (P : Prices) (z : Sector) (s : State) (n x : Nat) : Option State :=
  let f := fetch P z s n
  if useLine P s n && decide (f.slope≠0 ∧ f.cap ≤ f.slope*x) then
    if f.slope < 0 then some {s with l := max s.l x} else some {s with h := min s.h x}
  else none

def areaOK (P : Prices) (z : Sector) (s : State) (n : Nat) :=
  let D := mass s.xs .a + mass s.xs .b + mass s.xs .c
  let d := P.data (index n)
  let b := d.basic (P.rows d.id) z s
  decide (2*s.h+2*scale ≤ D+z.al) ||
    (useLine P s n && decide (0<d.a ∧
      b.cap-down (b.slope-3*d.a) s.l s.h + 3*d.a*(2*scale) ≤ 3*d.a*D))

def State.window (s : State) (z : Sector) : Window :=
  ⟨z.left,z.right,2^(s.l/scale),2^((s.h+scale-1)/scale)⟩

def inspect (P : Prices) (z : Sector) (s : State) (n v : Nat) :=
  areaOK P z s n &&
    lattice (s.window z) (divisor s.xs .a) (divisor s.xs .b) (divisor s.xs .c) v

def moreCost (P : Prices) (s : State) (n q : Nat) (j : Side) :=
  let d := P.data (index n)
  let t := d.minAt (P.rows d.id) j 5 q s.r
  3 * (t + if useA n && j=.a then d.a*q else 0)

def floorAfter (z : Sector) (s : State) (q : Nat) (j : Side) (g : Key) :=
  mass s.xs j + z.minimum j + q*g.lo

/-- A frontier certifies exclusion of all unlisted primes beginning with g. -/
def cutoff (P : Prices) (z : Sector) (s : State) (q : Nat) (j : Side) (g : Key) (n : Nat) :=
  let above := floorAfter z s q j g
  let f := fetch P z s n
  let e := moreCost P s n q j
  decide (5 ≤ g.p) &&
    (decide ((s.limit ≠ 0 ∧ s.limit ≤ g.p) ∨
       s.h < 3 * (roots s.xs+g.lo) ∨ s.h < above) ||
      (useLine P s n && decide (0≤e ∧ f.cap < down f.slope (max s.l above) s.h + e*g.lo)))

def ready (s : State) (z : Sector) (q : Nat) (j : Side) (g : Key) :=
  decide ((s.limit=0 ∨ g.p<s.limit) ∧ 3*(roots s.xs+g.lo)≤s.h ∧ floorAfter z s q j g ≤ s.h) &&
    !(s.xs.any fun a => a.key.p == g.p)

def candidate (s : State) (z : Sector) (q : Nat) (j : Side) (g : Key) :=
  let u := min s.r ((s.h-(mass s.xs j+z.minimum j))/g.lo)
  State.mk s.r q g.p s.l s.h (⟨g,j,q,u⟩ :: s.xs)

def takeSide (T : List Key) (P : Prices) (z : Sector) (s : State)
    (q : Nat) (j : Side) (u : Nat) : Option (List State) :=
  let k := u%128
  if cutoff P z s q j (T[k]?.getD ⟨0,0⟩) (u/128)
    then some (((T.take k).filter (ready s z q j)).map (candidate s z q j))
  else none

def branch (T : List Key) (P : Prices) (z : Sector) (s : State) (q u v w : Nat) :
    Option (List State) := do
  if ¬(0<q ∧ q≤s.r ∧ s.stage≤q) then none else
    let a ← takeSide T P z s q .a u
    let b ← takeSide T P z s q .b v
    let c ← takeSide T P z s q .c w
    return ⟨q-1,0,0,s.l,s.h,s.xs⟩ :: (a ++ b ++ c)

def State.setHigh (s : State) (i h : Nat) :=
  {s with xs := s.xs.modify i fun a => {a with h := h}}

def State.setLow (s : State) (i l : Nat) :=
  {s with xs := s.xs.modify i fun a => {a with l := l}}

def bisect (s : State) (i m : Nat) :=
  [s.setHigh i m, s.setLow i (m+1)]

def clip (s : State) (z : Sector) (i : Nat) : Option State := do
  let a ← s.xs[i]?
  let u := a.l + (s.h-(mass s.xs a.side+z.minimum a.side))/a.key.lo
  return s.setHigh i (min a.h u)

def execute (T : List Key) (P : Prices) (z : Sector) (s : State) (code : Nat) :
    Option (List State) :=
  let r := s.tighten z
  let u := code >>> 3
  match code%8 with
  | 0 => if dismiss P z r (u%8192) then some [] else none
  | 1 => (trim P z r (u%8192) ((u >>> 13)%524288)).map (fun x => [x])
  | 2 => some (bisect r (u%32) ((u >>> 5)%256))
  | 3 => branch T P z r (u%256) ((u >>> 8)%1048576) ((u >>> 28)%1048576) ((u >>> 48)%1048576)
  | 4 => if inspect P z r (u%8192) ((u >>> 18)% (2^(16*((u >>> 13)%32))))
           then some [] else none
  | 5 => (clip r z (u%32)).map (fun x => [x])
  | _ => none

def width (code : Nat) :=
  match code%8 with
  | 0 => 16
  | 1 => 35
  | 2 => 16
  | 3 => 71
  | 4 => 21+16*((code >>> 16)%32)
  | _ => 8

def run (T : List Key) (P : Prices) (z : Sector) :
    Nat → Nat → List State → Option (List State)
  | 0, _, goals => some goals
  | _+1, _, [] => none
  | n+1, code, s::ss =>
    match execute T P z s (code%2^520) with
    | none => none
    | some add => run T P z n (code >>> width code) (add ++ ss)

end ABC3.Sieve
