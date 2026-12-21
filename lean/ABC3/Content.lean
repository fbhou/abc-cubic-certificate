import ABC3.Pade
import ABC3.Core

open Polynomial Finset
namespace ABC3.Interpolation
noncomputable section
variable {p N j i k : ℕ}

theorem numerator_pos (hj : 0 < j) (hn : j < N) (i : ℕ) : 0 < numerator N j i := by
  have pos : 0 < N := hj.trans hn
  have h1 : 0 < side N (-(j:ℤ)) 0 i := by
    apply Finset.prod_pos
    intro r _
    push_cast
    nlinarith [show (j:ℤ) < N by exact_mod_cast hn]
  have h2 : 0 < side N (j:ℤ) 0 i := by
    apply Finset.prod_pos
    intro r _
    positivity
  unfold numerator
  have hf := Nat.factorial_pos i
  positivity

theorem side_unit (hp : p.Prime) (hN : p ∣ N) (hj : ¬p ∣ j) (i : ℕ) :
    ¬ (p:ℤ) ∣ side N j 0 i := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have dn : (p:ℤ) ∣ N := Int.natCast_dvd_natCast.mpr hN
  have dj : ¬ (p:ℤ) ∣ j := fun h => hj (Int.natCast_dvd_natCast.mp h)
  unfold side
  induction i with
  | zero => simpa using pp.not_dvd_one
  | succ i ih =>
    rw [prod_range_succ]
    intro h
    rcases pp.dvd_or_dvd h with a|a
    · exact ih a
    have v := dvd_sub a (dvd_mul_of_dvd_left dn ((↑(0:ℕ):ℤ)+1+i))
    apply dj
    simpa using v

theorem normalization_unit {D : ℤ} (hp : p.Prime) (hN : p ∣ N) (hj : ¬p ∣ j)
    (hD : D ∣ rawA N j i 0) : ¬p ∣ D.natAbs := by
  intro div
  apply side_unit hp hN hj i
  have e : rawA N j i 0 = side N j 0 i := by simp [rawA,side]
  rw [← e]
  exact dvd_trans (Int.natCast_dvd.mpr div) hD

theorem content_dvd (N j i p : ℕ) :
    (↑(p^(i*N.factorization p + i.factorial.factorization p)):ℤ) ∣ numerator N j i := by
  have a := Nat.ordProj_dvd N p
  have b := Nat.ordProj_dvd i.factorial p
  rw [pow_add,Nat.mul_comm i, pow_mul]
  have h := Nat.cast_dvd_cast (α:=ℤ) (mul_dvd_mul (pow_dvd_pow_of_dvd a i) b)
  push_cast at h ⊢
  unfold numerator
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _

def contactCoefficient (N j i k : ℕ) : ℤ :=
  (taylor 1 (mark (nodes N j i) (signed N j i))).coeff k

/-- Nonzero coefficients after a common primitive normalization.
The interval starts at zero even when the subtracted valuation is larger. -/
theorem normalized_content {D c : ℤ} (pos : 0 < j) (lt : j < N)
    (hp : p.Prime) (hN : p ∣ N) (hj : ¬p ∣ j) (hD : D ∣ rawA N j i 0)
    (hc : contactCoefficient N j i k = D*c) (nz : c ≠ 0) :
    i*N.factorization p + i.factorial.factorization p - k.factorial.factorization p ≤
       c.natAbs.factorization p := by
  let e := i*N.factorization p + i.factorial.factorization p
  have a : (↑(p^e):ℤ) ∣ (k.factorial:ℤ)*contactCoefficient N j i k :=
    (content_dvd N j i p).trans ((pade_contact pos lt i).2.2 k)
  rw [hc,mul_left_comm] at a
  have b := Int.natCast_dvd.mp a
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at b
  have co : (p^e).Coprime D.natAbs :=
    (hp.coprime_pow_of_not_dvd (normalization_unit hp hN hj hD)).symm
  have d := co.dvd_of_dvd_mul_left b
  have hn : c.natAbs ≠ 0 := by simpa using nz
  have hf := (Nat.factorial_pos k).ne'
  have val := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hf hn)).mp d
  rw [Nat.factorization_mul hf hn,Finsupp.add_apply] at val
  unfold e at val
  omega

theorem top_nonzero (hj : 0 < j) (hn : j < N) (i : ℕ) :
    contactCoefficient N j i (2*i+1) ≠ 0 := by
  have e : ((2*i+1).factorial:ℤ) * contactCoefficient N j i (2*i+1) = numerator N j i :=
    (pade_contact hj hn i).2.1
  intro h
  rw [h,mul_zero] at e
  exact (numerator_pos hj hn i).ne e

end
end ABC3.Interpolation

