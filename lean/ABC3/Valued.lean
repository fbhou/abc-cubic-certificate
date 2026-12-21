import ABC3.Joint
import ABC3.Core
import Mathlib.RingTheory.Valuation.Basic

namespace ABC3.Joint
open Finset

variable {R T ι : Type*} [CommRing R] [CommRing T] [IsDomain T] [DecidableEq ι]
variable (v : AddValuation T (WithTop ℝ))

omit [IsDomain T] in
theorem value_prod (s : Finset ι) (f : ι → T) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | insert i s hi ih => rw [prod_insert hi,v.map_mul,ih,sum_insert hi]

/-- A simultaneous transport estimate for a valuation ring. The low evaluation
of the bracket β is allowed to have a different value in every slot. -/
theorem transport (divides : ∀ a b : T, a ∣ b ↔ v a ≤ v b)
    (s : Finset ι) (θ : ι → R →+* T) (high : R →+* T) (η : ι → R)
    (ker : ∀ i ∈ s, ∀ x, θ i x = 0 ↔ η i ∣ x)
    (surj : ∀ i ∈ s, Function.Surjective (θ i))
    (X β : R) (d₀ d₁ : ℝ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (θ i (η j)) ≤ d₁)
    (contact : ∀ i ∈ s, (d₀ : WithTop ℝ) ≤ v (high (η i)))
    (budget : v (high β) ≤ s.card • (d₀ : WithTop ℝ))
    (low : ∀ i ∈ s, v (θ i β) + (s.card-1) • (d₁ : WithTop ℝ) ≤ v (θ i X)) :
    v (high β) ≤ v (high X) := by
  let J := Ideal.comap high (Ideal.span ({high β} : Set T))
  have test (y : R) : y ∈ J ↔ v (high β) ≤ v (high y) := by
    change high y ∈ Ideal.span ({high β} : Set T) ↔ _
    rw [Ideal.mem_span_singleton,divides]
  apply (test _).mp
  refine lift s θ η ker ?_ surj X β ?_ J ((test _).mpr le_rfl) ?_
  · intro i hi j hj hne he
    have h := sep i hi j hj hne
    rw [he,v.map_zero] at h
    exact (not_le_of_gt (WithTop.coe_lt_top d₁)) h
  · intro i hi
    rw [divides,v.map_mul,value_prod]
    refine le_trans (add_le_add_right ?_ _) (low i hi)
    rw [← card_erase_of_mem hi, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact sep i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
  · rw [test,map_prod,value_prod]
    refine budget.trans ?_
    rw [← Finset.sum_const]
    exact Finset.sum_le_sum contact

omit [IsDomain T] in
/-- A determinant of valuation t loses at most t on each column. -/
theorem det_left (nonneg : ∀ x, 0 ≤ v x) (u w y z X Y : T)
    {L : WithTop ℝ} (h1 : L ≤ v (u*X+w*Y)) (h2 : L ≤ v (y*X+z*Y)) :
    L ≤ v (u*z-w*y) + v X := by
  rw [← v.map_mul, show (u*z-w*y)*X=z*(u*X+w*Y)-w*(y*X+z*Y) by ring]
  apply v.map_le_sub
  · rw [v.map_mul]; exact h1.trans (le_add_of_nonneg_left (nonneg z))
  · rw [v.map_mul]; exact h2.trans (le_add_of_nonneg_left (nonneg w))

omit [IsDomain T] in
theorem det_right (nonneg : ∀ x, 0 ≤ v x) (u w y z X Y : T)
    {L : WithTop ℝ} (h1 : L ≤ v (u*X+w*Y)) (h2 : L ≤ v (y*X+z*Y)) :
    L ≤ v (u*z-w*y) + v Y := by
  rw [← v.map_mul, show (u*z-w*y)*Y=u*(y*X+z*Y)-y*(u*X+w*Y) by ring]
  apply v.map_le_sub
  · rw [v.map_mul]; exact h2.trans (le_add_of_nonneg_left (nonneg u))
  · rw [v.map_mul]; exact h1.trans (le_add_of_nonneg_left (nonneg y))

end ABC3.Joint

