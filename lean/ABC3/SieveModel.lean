import ABC3.SieveLattice
import ABC3.SieveTrace
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}


def height (x : ℕ) : ℝ := scale * bits x

theorem height_nonneg {x : ℕ} (h : 0<x) : 0≤height x :=
  mul_nonneg (by positivity) (bits_nonneg h)

theorem height_grow {x y : ℕ} (h : 0<x) (l : x≤y) : height x≤height y :=
  mul_le_mul_of_nonneg_left (bits_mono h l) (by positivity)

theorem height_pow (x n : ℕ) : height (x^n)=n*height x := by
  rw [height,bits_pow,height];ring

@[simp] theorem height_two : height 2=scale := by rw [height,bits_two,mul_one]
@[simp] theorem height_one : height 1=0 := by simp [height,bits]
theorem height_mul {x y : ℕ} (h : 0<x) (k : 0<y) :
    height (x*y)=height x+height y := by rw [height,bits_mul h k,height,height,mul_add]

def limb (t : Triple) (j : Side) := select j t.a t.b t.c
theorem limb_pos (t : Triple) (j : Side) : 0<limb t j := by
  cases j
  · exact t.ha
  · exact t.hb
  · exact t.hc
theorem limb_le (t : Triple) (j : Side) : limb t j ≤ t.c := by
  cases j
  · exact t.ca
  · exact t.cb
  · exact le_rfl

structure Atom where
  p : ℕ
  side : Side
  m : ℕ
  deriving DecidableEq

def Atom.valid (e : Atom) := e.p.Prime ∧ 0<e.m

def part (j : Side) (e : Atom) := if e.side=j then e.p^e.m else 1
def full (j : Side) (L : List Atom) := (L.map (part j)).prod

def Key.accurate (g : Key) := 2≤g.p ∧ 0<g.lo ∧ g.lo≤height g.p ∧ height g.p≤g.hi

def Mark.holds (a : Mark) (e : Atom) := a.key.accurate ∧ a.key.p=e.p ∧
  a.side=e.side ∧ a.l≤e.m ∧ e.m≤a.h

def cost (r : Row) (e : Atom) : ℝ := r.get e.side e.p e.m * height e.p

/-- A putative counterexample. The list records every prime just once. -/
structure Model (t : Triple) (P : Prices) (z : Sector) where
  bad : ¬t.Cubic
  small : t.c<2^215
  left : z.left*t.c ≤ t.a*2^160
  right : t.a*2^160 ≤ z.right*t.c
  lowerA : z.al ≤ height t.c-height t.a
  upperA : height t.c-height t.a ≤ z.ah
  lowerB : z.bl ≤ height t.c-height t.b
  upperB : height t.c-height t.b ≤ z.bh
  atoms : List Atom
  prime : ∀ e∈atoms, e.valid
  single : (atoms.map Atom.p).Nodup
  even : 2∈atoms.map Atom.p
  total : (atoms.map (fun e => height e.p)).sum=height t.R
  product : ∀ j, full j atoms=limb t j
  bills : ∀ i, i<P.count →
    let k := (P.data i).id
    (atoms.map (cost (P.rows k))).sum ≤ (z.fee k:ℝ)*scale+(P.rows k).d*height t.c

def State.unmarked (s : State) (e : Atom) :=
  e.m≤s.r ∧ (s.limit≠0 → s.stage≤e.m → e.p<s.limit)

def State.fits (s : State) (M : Model t P z) :=
  s.l≤height t.c ∧ height t.c≤s.h ∧
    ∃ E U : List Atom, M.atoms.Perm (E++U) ∧ List.Forall₂ Mark.holds s.xs E ∧
      ∀ e∈U, s.unmarked e

theorem Model.low (M : Model t P z) (j : Side) :
    (z.minimum j : ℝ) ≤ height t.c-height (limb t j) := by
  cases j
  · exact M.lowerA
  · exact M.lowerB
  · change ((0:ℕ):ℝ) ≤ height t.c-height t.c
    simp

end
end ABC3.Sieve
