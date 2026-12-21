import ABC3.Adjacent

namespace ABC3.Interpolation
open Polynomial Finset
noncomputable section

theorem side_plus {N j : ℕ} (hj : 0 < j) (i k : ℕ) : 0 < side N j i k := by
  apply Finset.prod_pos
  intro n _
  positivity

theorem side_minus {N j : ℕ} (hn : j < N) (i k : ℕ) : 0 < side N (-(j:ℤ)) i k := by
  apply Finset.prod_pos
  intro n _
  have h : (j:ℤ) < N := by exact_mod_cast hn
  nlinarith [Int.natCast_nonneg i,Int.natCast_nonneg n]

theorem raw_positive {N j i k : ℕ} (hj : 0 < j) (hn : j < N) (hk : k ≤ i) :
    0 < rawA N j i k :=
  mul_pos (mul_pos (Int.natCast_pos.mpr (Nat.choose_pos hk)) (side_minus hn _ _))
    (side_plus hj _ _)

theorem forward_zero (N j i : ℕ) : (forward N j i).eval 0 = side N j 0 i := by
  rw [forward,eval_finsetSum,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [eval_mul,eval_C,eval_pow];simp [rawA,side]
  · intro k _ ne; simp [zero_pow ne]

theorem backward_zero (N j i : ℕ) : (backward N j i).eval 0 = side N (-(j:ℤ)) 0 i := by
  rw [backward,eval_finsetSum,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [eval_mul,eval_C,eval_pow];simp [rawA,side]
  · intro k _ ne; simp [zero_pow ne]

theorem step_side (N j : ℤ) (i : ℕ) :
    side N j 0 (i+1) = side N j 0 i * (N*(1+i)+j) := by
  unfold side
  rw [prod_range_succ];simp

theorem wronskian_eval (N j i : ℕ) :
    (wronskian N j i).eval 0 = side N j 0 i * side N (-(j:ℤ)) 0 i * (2*j) := by
  rw [wronskian,eval_sub,eval_mul,eval_mul,forward_zero,forward_zero,backward_zero,
    backward_zero,step_side,step_side]
  ring

theorem wronskian_exact {N j : ℕ} (hj : 0 < j) (hn : j < N) (i : ℕ) :
    ∃ a : ℤ, a ≠ 0 ∧ wronskian N j i = (X-1)^(2*i+1)*C a := by
  have pos : 0 < (wronskian N j i).eval 0 := by
    rw [wronskian_eval]
    exact mul_pos (mul_pos (side_plus hj _ _) (side_minus hn _ _)) (by positivity)
  obtain ⟨w,eq⟩ := wronskian_dvd hj hn i
  have wn : w ≠ 0 := by
    intro e
    rw [eq,e,mul_zero,eval_zero] at pos
    exact (lt_irrefl _ pos)
  have lim := wronskian_limit N j i
  have ne : (X-1:ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℤ)
  have d : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  rw [eq,natDegree_mul (pow_ne_zero _ ne) wn,natDegree_pow,d] at lim
  obtain ⟨k,h⟩ := natDegree_eq_zero.mp (show w.natDegree=0 by omega)
  refine ⟨k,?_,by rw [h,eq]⟩
  intro hk
  apply wn; rw [← h,hk,map_zero]

theorem no_common {N j : ℕ} (hj : 0 < j) (hn : j < N) (i : ℕ)
    {K : Type} [Field K] [CharZero K] (x : K) (hx : x ≠ 1) :
    (forward N j i).eval₂ (Int.castRingHom K) x ≠ 0 ∨
    (backward N j i).eval₂ (Int.castRingHom K) x ≠ 0 := by
  cases i with
  | zero => left; simp [forward,rawA,side]
  | succ i =>
    by_contra! hz
    obtain ⟨a,ha,e⟩ := wronskian_exact hj hn i
    have z := congrArg (eval₂ (Int.castRingHom K) x) e
    simp only [wronskian,eval₂_sub,eval₂_mul,hz.1,hz.2,
      zero_mul,mul_zero,sub_zero,eval₂_pow,eval₂_X,eval₂_one,eval₂_C,Int.coe_castRingHom] at z
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hx)) (by exact_mod_cast ha : (a:K) ≠ 0)) z.symm

end
end ABC3.Interpolation

