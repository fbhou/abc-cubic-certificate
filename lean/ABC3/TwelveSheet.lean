/-! Integer witnesses for continuous strip estimates. All depth inputs
are in sixtieths. The additional factor of 2400 clears the scale of the
frequency grid and the factor 12 in the tent. -/
namespace ABC3.Twelve.FiniteCost

def precision : Nat := 10000000000000000
def level : Nat := 144000

def series (A B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, i, x => 2*x/(2*i+1)+series A B k (i+1) (x*A/B)

def logPart (a b : Nat) := series (a^2) (b^2) 20 0 (precision*a/b)
def logNat (x y : Nat) (up : Bool) : Nat :=
  let n := (x/y).log2
  let d := 2^n*y
  let a := n*logPart 1 3 + logPart (x-d) (x+d)
  if up then a+100*(n+1) else a

structure Line where
  l : Nat
  h : Nat
  a : Int
  b : Int
  deriving Repr

def Line.pay (den : Nat) (u : Line) : Int :=
  let x := u.b-u.a
  let f := if x=0 then 0 else x*(logNat u.h u.l (decide (x<0)):Int)/(↑(u.h-u.l):Int)
  den*(f+((precision:Int)*u.a/u.l)+((precision:Int)* -u.b/u.h))/(level:Int)

structure Band where
  j : Nat
  i : Nat
  k : Nat
  l : Nat
  h : Nat
  deriving Repr

def Band.width (a : Band) := 2*a.i+1

structure Charge where
  first : Nat
  extra : Nat
  deriving Repr

structure Anchor where
  p : Nat
  t : Nat
  d : Nat
  loss1 : Nat
  loss2 : Nat
  clipped : Bool
  w : Nat
  deriving Repr

def gap (p : Nat) := if p=2 then 60 else 30
def Anchor.cross (M : Anchor) : Int := gap M.p * 2400
def Anchor.factor (M : Anchor) := max 1 M.w
def Anchor.den (M : Anchor) := 200*M.factor
def Anchor.half (M : Anchor) (n : Nat) : Int := if M.w=0 then 0 else n
def Anchor.depth (M : Anchor) : Int := M.t*2400
def Anchor.cost (M : Anchor) : Int := M.d*2400
def Anchor.tau (M : Anchor) (k : Nat) : Int :=
  if k=1 then 0 else (if k=2 then M.loss1 else M.loss2)*2400

/-- A low primary strip is encoded by 16·lag + representative. -/
def rep (u : Nat) := u%16
def lag (u : Nat) := u/16
def ratio (p u : Nat) := p^(lag u)
def mod (p : Nat) := if p=2 then 3 else 4

def related (p j u : Nat) : Bool :=
  let y := rep u
  let z := y*ratio p u
  let m := mod p
  decide ((y=1 ∨ y=5) ∧ (0<lag u ∨ y<j) ∧
    (j%m=z%m ∨ (j+z)%m=0))

def prior (M : Anchor) (j l h u : Nat) : Bool :=
  let q := ratio M.p u
  related M.p j u &&
    decide (M.den*q*rep u ≤ l ∧ h ≤ M.den*q*(12-rep u))

/-- X and Y lists give simultaneous equations on the two columns.
Modes 0 and 1 take one of the two affine bounds for the loss.
A mode ≥2 specifies a central recovery using the indicated low slot. -/
structure Slice where
  h : Nat
  xs : List Nat
  ys : List Nat
  mode : Nat
  deriving Repr

def center (M : Anchor) (b : Band) (l : Nat) (s : Slice) : Bool :=
  let u := s.mode - 2
  decide (s.mode<2) || (prior M b.j l s.h u &&
    decide (0<lag u ∧ M.d ≤ (ratio M.p u-1)*M.t))

def admissible (M : Anchor) (b : Band) (l : Nat) (s : Slice) :=
  decide (l<s.h ∧ s.xs.Nodup ∧ s.ys.Nodup) &&
  s.xs.all (fun u => prior M b.j l s.h u &&
    decide (b.width ≤ ratio M.p u ∨ s.h ≤ 6*M.den*ratio M.p u)) &&
  s.ys.all (fun u => prior M b.j l s.h u &&
    decide (ratio M.p u ≤ b.width ∨ 6*M.den*ratio M.p u ≤ l)) &&
  center M b l s

def least (cap : Int) (f : Nat → Int) : List Nat → Int
  | [] => cap
  | u::us => min (f u) (least cap f us)

def depthX (M : Anchor) (us : List Nat) (z : Nat) : Int :=
  let r := (us.length-1:Nat)
  least (us.length*M.cost)
    (fun u => (ratio M.p u:Int)*(M.depth-r*M.cross)-2*M.half z) us
def depthY (M : Anchor) (us : List Nat) (z : Nat) : Int :=
  let r := (us.length-1:Nat)
  least (us.length*M.cost)
    (fun u => 2*M.half z-(ratio M.p u:Int)*(M.depth+r*M.cross)) us

def lead (M : Anchor) (b : Band) (c : Charge) (s : Slice) (z : Nat) : Int :=
  min (c.first*2400+M.half z+depthX M s.xs z)
      (b.width*M.depth+c.extra*2400-M.half z+depthY M s.ys z)

def remainder (M : Anchor) (b : Band) (s : Slice) (z : Nat) : Int :=
  let x := M.half z
  let u := if s.mode=0 then M.depth-2*x else if s.mode=1 then 2*x-M.depth else M.cost
  let r := if b.k=1 ∨ M.clipped then 0 else min 0 (u-M.tau b.k)
  ((b.k:Int)-1)*min x (M.depth-x)+r

def value (M : Anchor) (b : Band) (c : Charge) (s : Slice) (z : Nat) :=
  lead M b c s z + remainder M b s z

def stroke (M : Anchor) (b : Band) (c : Charge) (l : Nat) (s : Slice) : Line :=
  ⟨l,s.h,value M b c s l,value M b c s s.h⟩

def well (M : Anchor) (b : Band) : Nat → List Slice → Bool
  | l, [] => decide (l=b.h*M.factor)
  | l, s::ss => admissible M b l s && well M b s.h ss

def income (M : Anchor) (b : Band) (c : Charge) : Nat → List Slice → Int
  | _, [] => 0
  | l, s::ss => Line.pay M.den (stroke M b c l s) + income M b c s.h ss

def alive (M : Anchor) (b : Band) (s : List Slice) := well M b (b.l*M.factor) s
def total (M : Anchor) (b : Band) (c : Charge) (s : List Slice) := income M b c (b.l*M.factor) s

structure Plan where
  band : Band
  grade : Charge
  parts : List Slice

def Plan.ready (M : Anchor) (s : Plan) := alive M s.band s.parts
def Plan.value (M : Anchor) (s : Plan) := total M s.band s.grade s.parts

def qualified (M : Anchor) (ss : List Plan) (price : Int) :=
  ss.all (Plan.ready M) && decide (price ≤ (ss.map (Plan.value M)).sum)

structure Book where
  gear : Anchor
  rows : List Plan
  price : Int
  checked : qualified gear rows price

end ABC3.Twelve.FiniteCost

/-! Zero-weight arithmetic. Depths here are signed multiples of 1/60.
The coordinates for two consecutive pairs are listed in time order. -/
namespace ABC3.Twelve.FiniteCost

inductive Kind
 | pole
 | flat
 | unit (order : Nat)
 deriving DecidableEq, Repr

structure Fixed where
  p : Nat
  kind : Kind
  d : Nat
  s : Nat
  t : Nat
  a : Int
  b : Int
  content : Nat
  deriving Repr

/-- A code stores the auxiliary index, the lag and the low embedding. -/
def aux (u : Nat) := u/256
def loc (u : Nat) := u%256
def q (p u : Nat) := ratio p (loc u)
def y (u : Nat) := rep (loc u)
def ord (u : Nat) := lag (loc u)

def maxIndex (second : Bool) (j : Nat) :=
  if second then (if j=1 then 3 else 0)
  else (if j=1 then 5 else 1)

def trimming (second : Bool) := if second then 38 else 34
def baseLow (second : Bool) (u : Nat) :=
  2400*aux u + y u*200 + trimming second*aux u
def baseHigh (second : Bool) (u : Nat) :=
  2400*(aux u+1) - y u*200 - trimming second*aux u
def same (p j u : Nat) := j%(mod p) == (y u*q p u)%(mod p)
def openLow (second : Bool) (p j l h u : Nat) :=
  related p j (loc u) &&
  decide (aux u ≤ maxIndex second (y u) ∧ q p u*baseLow second u≤l ∧
    h≤q p u*baseHigh second u)
def oneLow (second : Bool) (p j l h u : Nat) :=
  openLow second p j l h u && (aux u==0)
def plusLow (second : Bool) (p j l h u : Nat) :=
  openLow second p j l h u && same p j u
def minusLow (second : Bool) (p j l h u : Nat) :=
  openLow second p j l h u && !(same p j u)

def sameUnit (p j i r u : Nat) :=
  let m := mod p
  let s := m*r
  let k := q p u*y u
  let a := if same p j u then j else j+k
  let b := if same p j u then k else 0
  if i%2=0 then a%s == b%s
  else (r%2==0) && (a%s==(b+m*(r/2))%s)

/-- At poles an axis list deepens one column, and a transverse equation
may still be used on the higher layers. At flat flags both earlier
slots in a chain have strictly smaller frequency. -/
inductive Method
 | plain
 | axis (xs : List Nat) (opposite : Nat)
 | pair (u v : Nat)
 | doublePair (u v r s : Nat)
 | single (u : Nat)
 | chain (u v : Nat)
 | unit (u : Nat)
 deriving Repr

structure Segment where
  h : Nat
  how : Method
  deriving Repr

def ready (second : Bool) (f : Fixed) (b : Band) (l h : Nat) : Method → Bool
 | .plain => true
 | .axis xs u => (f.kind==.pole) && (0<f.s) && decide xs.Nodup &&
    xs.all (plusLow second f.p b.j l h) &&
    (u==0 || minusLow second f.p b.j l h u)
 | .pair u v => (f.kind==.pole) && (0<f.s) && plusLow second f.p b.j l h u &&
    minusLow second f.p b.j l h v
 | .doublePair u v r s => (f.kind==.pole) && (0<f.s) &&
    plusLow second f.p b.j l h u && minusLow second f.p b.j l h v &&
    plusLow second f.p b.j l h r && minusLow second f.p b.j l h s &&
    decide (max (ord r) (ord s) < min (ord u) (ord v))
 | .single u => (f.kind==.flat) && (b.i==0) && oneLow second f.p b.j l h u
 | .chain u v => (f.kind==.flat) && oneLow second f.p b.j l h u &&
    oneLow second f.p b.j l h v && decide (0<ord v ∧ ord v<ord u)
 | .unit u => match f.kind with
    | .unit r => oneLow second f.p b.j l h u && sameUnit f.p b.j b.i r u
    | _ => false

def layers (k : Nat) (a b c : Int) : Int :=
  if k=1 then 0 else if k=2 then min 0 (a+c)
  else min (min 0 a) (min (2*a+c) (b+c))

def poleDepth (f : Fixed) (j : Nat) (xs : List Nat) :=
  let r := xs.length-1
  let left := least (xs.length*f.d)
    (fun u => (q f.p u:Int)*((y u:Int)*f.s-(r:Int)*gap f.p)) xs
  max 0 (min (j*f.s:Int) left)

def boostPair (f : Fixed) (b : Band) (n : Nat) :=
  let base := (n:Int)*f.d + layers b.k f.a f.b f.d
  if b.k=3 ∧ f.a≤ -(f.d:Int) ∧ f.b≤2*f.a
    then max base ((b.k:Int)*f.d+layers b.k f.a f.b 0)
    else base

def estimate (f : Fixed) (b : Band) (u : Method) : Int :=
  let base := (b.k:Int)*(12*b.i+b.j)*f.content +
    (if f.kind==.flat then (b.i:Int)*f.s else 0)
  let rem := layers b.k f.a f.b 0
  base + match u with
    | .plain => rem
    | .axis xs v => poleDepth f b.j xs + layers b.k f.a f.b (if v=0 then 0 else f.d)
    | .pair .. => boostPair f b 1
    | .doublePair .. => boostPair f b 2
    | .single _ => rem + f.t
    | .chain .. => rem + f.d
    | .unit _ => rem + (60/f.p:Nat)

def flatAmount (v : Int) (a b : Nat) : Int :=
  (precision*v*(200:Int)*(b-a))/(60*(a:Int)*b)

def fit (second : Bool) (f : Fixed) (b : Band) : Nat → List Segment → Bool
  | l, [] => l==b.h
  | l, s::ss => decide (l<s.h) && ready second f b l s.h s.how &&
      fit second f b s.h ss

def revenue (f : Fixed) (b : Band) : Nat → List Segment → Int
  | _, [] => 0
  | l, s::ss => flatAmount (estimate f b s.how) l s.h + revenue f b s.h ss

structure FixedRow where
  band : Band
  parts : List Segment

def sufficient (second : Bool) (f : Fixed) (l : List FixedRow) (n : Int) :=
  l.all (fun v => fit second f v.band v.band.l v.parts) &&
  decide (n ≤ (l.map (fun v => revenue f v.band v.band.l v.parts)).sum)

structure Grant where
  second : Bool
  spec : Fixed
  rows : List FixedRow
  price : Int
  certified : sufficient second spec rows price

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost

def poly (x : Nat) : List Nat → Nat
 | [] => 0
 | a::as => a+x*poly x as

/-- h(y)=f(1+y), verified at more points than the degree. -/
def transTest (f h : List Nat) : Bool :=
  decide (h.length=f.length) &&
    (List.range (f.length+1)).all (fun j => decide (poly (1+j) f=poly j h))

def slope (p : Nat) (di : Bool) : Nat :=
  if p=2 then (if di then 45 else 30) else (if di then 30 else 60)

def reach (p : Nat) (di : Bool) := if p=2 then (if di then 150 else 120) else 60+slope p di

def ordEnough (p : Nat) (n : Nat) (cost : Nat) :=
  n % (p^((cost+59)/60)) == 0

def primaryTest (p i : Nat) (f h : List Nat) : Bool :=
  decide ((f[0]?.getD 0)%p ≠ 0 ∧ (f[i]?.getD 0)%p ≠ 0 ∧
    (h[i]?.getD 0)=f[i]?.getD 0) &&
    (List.range (i+1)).all (fun k => ordEnough p (h[k]?.getD 0) (60*(i-k)))

def verticalTest (p : Nat) (di : Bool) (i : Nat) (h : List Nat) (a : Charge) :=
  (List.range (i+1)).all (fun k =>
     ordEnough p (h[k]?.getD 0) (a.first-k*reach p di))

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

def factTest (p : Nat) (f : List Nat) :=
  (List.range 42).all fun k =>
    let v := f[k]?.getD 0
    decide (factorial k % p^v=0 ∧ factorial k % p^(v+1)≠0)

def transverseTest (p : Nat) (di : Bool) (i : Nat) (f : List Nat) (a : Charge) :=
  decide (i ≤ 5 ∧ a.extra≤120*i) &&
    (List.range (4*i+1)).all fun l =>
      let k := 2*i+1+l
      let v := i*(if p=2 then 2 else 1)+(f[i]?.getD 0)-(f[k]?.getD 0)
      decide (a.extra ≤ 60*v+l*slope p di)

structure Factors where
  p : Nat
  valuation : List Nat
  prices : List (Charge × Charge)
  deriving Repr

def Factors.get (d : Factors) (i : Nat) (di : Bool) :=
  let w := d.prices[i]?.getD (⟨0,0⟩,⟨0,0⟩)
  if di then w.2 else w.1

def Factors.checked (d : Factors) :=
  factTest d.p d.valuation &&
   (List.range 6).all fun i =>
     (transverseTest d.p false i d.valuation (d.get i false) &&
      transverseTest d.p true i d.valuation (d.get i true))

structure Shift where
  j : Nat
  i : Nat
  input : List Nat
  translated : List Nat
  deriving Repr

def Shift.test (r : Shift) (v : Factors) :=
  primaryTest v.p r.i r.input r.translated &&
  verticalTest v.p false r.i r.translated (v.get r.i false) &&
  verticalTest v.p true r.i r.translated (v.get r.i true)

end ABC3.Twelve.FiniteCost

