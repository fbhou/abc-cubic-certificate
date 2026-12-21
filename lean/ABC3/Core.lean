import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open UniqueFactorizationMonoid
namespace ABC3

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hab : a ≤ b
  add : a + b = c
  cop : a.Coprime b

noncomputable def bits (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem bits_mono {n k : ℕ} (h : 0 < n) (hk : n ≤ k) : bits n ≤ bits k :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hk)) ln2.le

theorem bits_nonneg {n : ℕ} (h : 0 < n) : 0 ≤ bits n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ n)) ln2.le

theorem bits_mul {n k : ℕ} (h : 0 < n) (hk : 0 < k) : bits (n*k) = bits n + bits k := by
  unfold bits
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

@[simp] theorem bits_pow (n k : ℕ) : bits (n^k) = k * bits n := by
  unfold bits
  rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

@[simp] theorem bits_two : bits 2 = 1 := by
  simp [bits, ln2.ne']

theorem bits_le_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : bits x ≤ bits y ↔ x ≤ y := by
  unfold bits
  rw [div_le_div_iff_of_pos_right ln2, Real.log_le_log_iff (by positivity) (by positivity)]
  exact Nat.cast_le

theorem bits_prod {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ p ∈ s, 0 < f p) :
    bits (∏ p ∈ s, f p) = ∑ p ∈ s, bits (f p) := by
  unfold bits
  simp only [Nat.cast_prod, Real.log_prod (f := fun p => (f p : ℝ))
    (s := s) (by intro p hp; exact_mod_cast (hf p hp).ne'), div_eq_mul_inv, Finset.sum_mul]

theorem bits_factor {x : ℕ} (hx : 0 < x) :
    bits x = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * bits p := by
  calc
    _ = bits (∏ p ∈ x.primeFactors, p ^ x.factorization p) :=
      congrArg bits (Nat.prod_primeFactors_pow_factorization hx.ne')
    _ = _ := by
      rw [bits_prod _ _ (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _)]
      simp

theorem bits_radical (x : ℕ) : bits (radical x) = ∑ p ∈ x.primeFactors, bits p := by
  rw [Nat.radical_eq_prod_primeFactors, bits_prod _ _ (fun _ hp => Nat.pos_of_mem_primeFactors hp)]

theorem mult_pos {x p : ℕ} (hp : p ∈ x.primeFactors) : 1 ≤ x.factorization p := by
  obtain ⟨h,d,n⟩ := Nat.mem_primeFactors.mp hp
  exact h.factorization_pos_of_dvd n d

theorem excess {x : ℕ} (hx : 0 < x) :
    bits x - bits (radical x) =
      ∑ p ∈ x.primeFactors, ((x.factorization p : ℝ)-1) * bits p := by
  rw [bits_factor hx, bits_radical, ← Finset.sum_sub_distrib]
  simp [sub_mul]

namespace Triple
variable (t : Triple)
theorem hb : 0 < t.b := t.ha.trans_le t.hab
theorem hc : 0 < t.c := by rw [← t.add]; exact Nat.add_pos_left t.ha _
theorem ac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
theorem bc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
theorem twice : t.c ≤ 2 * t.b := by have := t.add; have := t.hab; omega
theorem ca : t.a ≤ t.c := by rw [← t.add]; omega
theorem cb : t.b ≤ t.c := by rw [← t.add]; omega

noncomputable def R := radical (t.a * t.b * t.c)
/-- The stronger test proved in the finite range below 2^36. -/
def Good : Prop := t.c^2 < t.R^5
theorem rpos : 0 < t.R := Nat.radical_pos _
theorem splitR : t.R = radical t.a * radical t.b * radical t.c := by
  unfold R
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (t.ac.mul_left t.bc)),
      radical_mul (Nat.coprime_iff_isRelPrime.mp t.cop)]
theorem splitBits : bits t.R = bits (radical t.a) + bits (radical t.b) + bits (radical t.c) := by
  rw [t.splitR, bits_mul (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) (Nat.radical_pos _),
    bits_mul (Nat.radical_pos _) (Nat.radical_pos _)]

theorem bad_iff : ¬t.Good ↔ 5 * bits t.R ≤ 2 * bits t.c := by
  rw [Good, not_lt, ← bits_le_iff (pow_pos t.rpos 5) (pow_pos t.hc 2), bits_pow, bits_pow]
  norm_num

end Triple
end ABC3
