import ABC3.Marks
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

open Finset
namespace ABC3.Interpolation

theorem split_at {i k : ℕ} (h : k ≤ i) (f : ℕ → ℤ) :
    (∏ r ∈ range (i+1), f r) =
     ((∏ r ∈ range k, f (k-1-r)) * f k) * (∏ r ∈ range (i-k), f (k+1+r)) := by
  rw [prod_range_reflect,← prod_range_succ,← prod_range_add,show k+1+(i-k)=i+1 by omega]

theorem erase_at {i k : ℕ} (h : k ≤ i) (f : ℕ → ℤ) :
    (∏ r ∈ (range (i+1)).erase k, f r) =
     (∏ r ∈ range k, f (k-1-r)) * (∏ r ∈ range (i-k), f (k+1+r)) := by
  let g := fun r => if r=k then 1 else f r
  have e : (∏ r ∈ range (i+1), g r) = ∏ r ∈ (range (i+1)).erase k, f r := by
    rw [← Finset.mul_prod_erase _ _ (show k ∈ range (i+1) from mem_range.mpr (by omega)),
      show g k=1 by simp [g], one_mul]
    exact Finset.prod_congr rfl (fun a ha => ite_eq_right (mem_erase.mp ha).1)
  rw [← e,split_at h,show g k = 1 by simp [g],mul_one]
  · congr 1
    · apply Finset.prod_congr rfl
      intro r hr
      rw [mem_range] at hr
      exact ite_eq_right (by omega)
    · apply Finset.prod_congr rfl
      intro r _
      exact ite_eq_right (by omega)

def side (N j : ℤ) (lo len : ℕ) : ℤ :=
  ∏ r ∈ range len, (N*((lo:ℤ)+1+r)+j)

theorem side_join (N j : ℤ) {i k : ℕ} (h : k ≤ i) :
    side N j 0 k * side N j k (i-k) = side N j 0 i := by
  unfold side
  have e := prod_range_add (fun r : ℕ => N*((0:ℤ)+1+r)+j) k (i-k)
  rw [show k+(i-k)=i by omega] at e
  simp only [Nat.cast_zero]
  rw [e]
  congr 1
  apply prod_congr rfl
  intro r _
  push_cast
  ring

def difference (N : ℕ) (k r : ℕ) : ℤ := (N:ℤ)*((k:ℤ)-r)

theorem diff_left {r k : ℕ} (h : r < k) (N : ℕ) :
    difference N k (k-1-r) = (N:ℤ)*(r+1) := by
  unfold difference
  rw [Nat.cast_sub (by omega : r ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

theorem diff_right (r k N : ℕ) :
    difference N k (k+1+r) = (-1:ℤ)*((N:ℤ)*(r+1)) := by
  unfold difference
  push_cast
  ring

theorem diag (N : ℕ) {i k : ℕ} (h : k ≤ i) :
    (∏ r ∈ (range (i+1)).erase k, difference N k r) =
    (-1:ℤ)^(i-k) * N^i * k.factorial * (i-k).factorial := by
  rw [erase_at h]
  have f (l : ℕ) : (∏ r ∈ range l, (N:ℤ)*(r+1)) = (N:ℤ)^l * l.factorial := by
    rw [prod_mul_distrib,prod_const,card_range,Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [prod_congr (s₁:=range k) rfl (fun r hr => diff_left (mem_range.mp hr) N)]
  simp_rw [diff_right]
  rw [prod_mul_distrib (s:=range (i-k)),prod_const,card_range,f,f]
  have pw : (N:ℤ)^i = (N:ℤ)^k * N^(i-k) := by rw [← pow_add,show k+(i-k)=i by omega]
  rw [pw];ring

theorem cross (N j : ℕ) {i k : ℕ} (h : k ≤ i) :
    (∏ r ∈ range (i+1), (difference N k r + j)) =
    (side N j 0 k * j) * ((-1:ℤ)^(i-k) * side N (-(j:ℤ)) 0 (i-k)) := by
  rw [split_at h]
  have a : (∏ r ∈ range k, (difference N k (k-1-r)+j)) = side N j 0 k := by
    apply prod_congr rfl
    intro r hr
    rw [diff_left (mem_range.mp hr)]
    ring
  have b : (∏ r ∈ range (i-k), (difference N k (k+1+r)+j)) =
      (-1:ℤ)^(i-k) * side N (-(j:ℤ)) 0 (i-k) := by
    unfold side
    have pw : (-1:ℤ)^(i-k) = ∏ _r ∈ range (i-k), (-1:ℤ) := by rw [prod_const,card_range]
    rw [pw,← prod_mul_distrib]
    apply prod_congr rfl
    intro r _
    rw [diff_right]
    ring
  rw [a,b]
  simp [difference]

end ABC3.Interpolation

