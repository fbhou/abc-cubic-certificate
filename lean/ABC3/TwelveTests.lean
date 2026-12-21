import ABC3.TwelveRows

namespace ABC3.Twelve

inductive Test
  | B
  | C
  | X
  | S
  | D
  deriving DecidableEq, Inhabited, Repr

namespace Test
open Leg Profile
def src : Test → Source
 | B => dataB | C => dataC | X => dataX | S => dataS | D => dataD

def shape : Test → Profile
 | B | C | X => first
 | S | D => second

def left : Test → Leg
 | B | C | S => pole
 | X => doublePole
 | D => doubleAct

def right : Test → Leg
 | B | S => act
 | C => pole
 | X | D => doubleAct

def sum : Test → Leg
 | B | S => pole
 | C => act
 | X => doubleAct
 | D => doublePole

def start : Test → ℕ
 | B | C | X => 0
 | S | D => 5

def stop (_ : Test) := 40

def uses (τ : Test) (t : Triple) (i : ℕ) := τ.start ≤ i ∧ i < τ.stop ∧ cell t i
def dihedral : Test → Bool | X | D => true | _ => false
def realCircle : Test → Bool | D => true | _ => false

theorem drift (τ : Test) : τ.src.d = τ.shape.slope := by cases τ <;> rfl
theorem applicable (τ : Test) {t : Triple} {i : ℕ} (h : τ.uses t i) : i < 40 := by
  have b := h.2.1
  have c : τ.stop ≤ 40 := by cases τ <;> decide
  exact b.trans_le c

end Test

def baseCol (P : Profile) (l : Leg) : Column :=
  match P, l with
  | .first, .act => dataB.b
  | .first, .pole => dataB.a
  | .first, .doubleAct => dataX.b
  | .first, .doublePole => dataX.a
  | .second, .act => dataS.b
  | .second, .pole => dataS.a
  | .second, .doubleAct => dataD.a
  | .second, .doublePole => dataD.c

theorem Test.left_eq (τ : Test) : τ.src.a = baseCol τ.shape τ.left := by cases τ <;> rfl
theorem Test.right_eq (τ : Test) : τ.src.b = baseCol τ.shape τ.right := by cases τ <;> rfl
theorem Test.sum_eq (τ : Test) : τ.src.c = baseCol τ.shape τ.sum := by cases τ <;> rfl

noncomputable def Leg.refSlope (l : Leg) (P : Profile) : ℝ :=
  match l with
  | .act => P.mu
  | .doubleAct => P.mu/2
  | _ => 0

theorem Test.slope_total (τ : Test) :
    τ.left.refSlope τ.shape + τ.right.refSlope τ.shape + τ.sum.refSlope τ.shape = τ.shape.mu := by
  cases τ <;> simp [sum,left,right,Leg.refSlope]

end ABC3.Twelve

namespace ABC3.Twelve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ordinary_table (P : Profile) (l : Leg) : l.check P (baseCol P l) := by
  cases P <;> cases l <;> decide +kernel

theorem ordinary_bound (P : Profile) (l : Leg) {p m : ℕ} (hp : 5 ≤ p) (hm : 0 < m) :
    ((baseCol P l).get p m : ℝ) ≤ 1000000 * l.rate P m :=
  Leg.get_ordinary (ordinary_table P l) (by cases P <;> cases l <;> rfl) hp hm

end ABC3.Twelve

