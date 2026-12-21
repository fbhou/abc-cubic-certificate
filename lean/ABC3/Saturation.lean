import ABC3.Core
open UniqueFactorizationMonoid
namespace ABC3
noncomputable section

theorem sum_clipped {ι : Type} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i) (hs : B ≤ ∑ i ∈ s, f i) :
    B ≤ ∑ i ∈ s, min B (f i) := by
  by_cases h : ∃ i ∈ s, B ≤ f i
  · obtain ⟨i, hi, hle⟩ := h
    simpa [min_eq_left hle] using
      (Finset.single_le_sum (f := fun j => min B (f j)) (fun j hj => le_min hb (hf j hj)) hi)
  · push Not at h
    rwa [Finset.sum_congr rfl (fun i hi => min_eq_right (h i hi).le)]

def charge (B D : ℕ) (p m : ℕ) : ℝ :=
  min (B : ℝ) ((5 * B / (D:ℝ)) * (((m:ℝ)-1) * bits p))

def paid (B D x : ℕ) : ℝ := ∑ p ∈ x.primeFactors, charge B D p (x.factorization p)

theorem pay {x B D : ℕ} (hx : 0 < x) (hd : 0 < D)
    (h : B = 0 ∨ D ≤ 5 * (bits x - bits (radical x))) : (B : ℝ) ≤ paid B D x := by
  have hr : (0:ℝ) < D := by exact_mod_cast hd
  unfold paid charge
  apply sum_clipped _ _ (by positivity)
  · intro p hp
    have he : (1:ℝ) ≤ x.factorization p := by exact_mod_cast mult_pos hp
    have hl := bits_nonneg (Nat.pos_of_mem_primeFactors hp)
    exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr he) hl)
  · rw [← Finset.mul_sum, ← excess hx]
    rcases h with rfl | h
    · simp
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) B)]

def reserve (e₂ e₃ e₅ e₇ : ℤ) (p : ℕ) : ℝ :=
  if p = 2 then e₂ else if p = 3 then e₃ else if p = 5 then e₅ else if p = 7 then e₇ else 0

theorem even_product (t : Triple) : 2 ∈ (t.a*t.b*t.c).primeFactors := by
  apply Nat.prime_two.mem_primeFactors _ (Nat.mul_pos (Nat.mul_pos t.ha t.hb) t.hc).ne'
  rw [Nat.prime_two.dvd_mul, Nat.prime_two.dvd_mul]
  have := t.add
  omega

theorem reserve_lower (t : Triple) (e₂ e₃ e₅ e₇ : ℤ) (e3 : e₃ ≤ 0) (e5 : e₅ ≤ 0) (e7 : e₇ ≤ 0) :
    let r := reserve e₂ e₃ e₅ e₇
    (e₂:ℝ) + e₃ + e₅ + e₇ ≤
      (∑ p ∈ t.a.primeFactors, r p) + (∑ p ∈ t.b.primeFactors, r p) +
      (∑ p ∈ t.c.primeFactors, r p) := by
  intro r
  rw [← Finset.sum_union t.cop.disjoint_primeFactors, ← Nat.primeFactors_mul t.ha.ne' t.hb.ne',
    ← Finset.sum_union (t.ac.mul_left t.bc).disjoint_primeFactors,
    ← Nat.primeFactors_mul (Nat.mul_pos t.ha t.hb).ne' t.hc.ne']
  let U := (t.a*t.b*t.c).primeFactors
  let L : Finset ℕ := {2,3,5,7}
  have he : (∑ p ∈ L, r p) = (e₂:ℝ) + e₃ + e₅ + e₇ := by
    norm_num [L, r, reserve]; ring
  rw [← he]
  change (∑ p ∈ L, r p) ≤ ∑ p ∈ U, r p
  have hh : (∑ p ∈ L, r p) = ∑ p ∈ U ∪ L, r p := by
    apply Finset.sum_subset Finset.subset_union_right
    intro p _ h
    simp [L] at h
    simp [r,reserve,h.1,h.2.1,h.2.2.1,h.2.2.2]
  rw [hh, ← Finset.sum_sdiff (s₁ := U) (s₂ := U ∪ L) Finset.subset_union_left]
  refine add_le_of_nonpos_left (Finset.sum_nonpos ?_)
  intro p hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hp).2 (even_product t)
  simp only [r, reserve, ite_eq_right h2]
  split_ifs <;> norm_cast

end
end ABC3

