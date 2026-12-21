import ABC3.Core
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace ABC3.Logarithms
open Finset Real

def scale : ℕ := 10^16

def iter (a b : ℕ) : ℕ → ℕ
  | 0 => scale*a/b
  | k+1 => iter a b k * (a^2)/(b^2)

def raw (a b : ℕ) : ℕ := ∑ i ∈ range 20, 2*iter a b i / (2*i+1)

theorem floor_pair (x y : ℕ) (hy : 0 < y) :
    ((x/y : ℕ):ℝ) ≤ (x:ℝ)/y ∧ (x:ℝ)/y ≤ ((x/y : ℕ):ℝ)+1 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self x y
  · exact_mod_cast ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self (x/y))).le

theorem iter_error (a b : ℕ) (hb : 0 < b) (small : 3*a ≤ b) (k : ℕ) :
    let x := (a:ℝ)/b
    (iter a b k:ℝ) ≤ scale*x^(2*k+1) ∧ scale*x^(2*k+1) ≤ (iter a b k:ℝ)+9/8 := by
  intro x
  have hx : x ≤ 1/3 := by
    dsimp [x]; rw [div_le_iff₀ (by positivity)]
    linarith [show (3:ℝ)*a ≤ b by exact_mod_cast small]
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  induction k with
  | zero =>
    have H := floor_pair (scale*a) b hb
    simp only [Nat.cast_mul] at H
    simp only [iter,Nat.mul_zero, zero_add, pow_one,x]
    rw [← mul_div_assoc]
    exact ⟨H.1,by linarith [H.2]⟩
  | succ k ih =>
    have H := floor_pair (iter a b k * a^2) (b^2) (by positivity)
    simp only [Nat.cast_mul,Nat.cast_pow] at H
    have step : (iter a b k:ℝ)*a^2/(b:ℝ)^2=(iter a b k:ℝ)*x^2 := by
      rw [mul_div_assoc, ← div_pow]
    rw [step] at H
    rw [iter,show 2*(k+1)+1=2*k+1+2 by omega,pow_add,← mul_assoc]
    have x2 := pow_le_pow_left₀ h0 hx 2
    constructor
    · exact H.1.trans (mul_le_mul_of_nonneg_right ih.1 (sq_nonneg _))
    · linarith only [H.2,x2,mul_le_mul_of_nonneg_right ih.2 (sq_nonneg x)]

theorem raw_error (a b : ℕ) (hb : 0 < b) (small : 3*a ≤ b) :
    let x := (a:ℝ)/b
    (raw a b:ℝ) ≤ scale*log ((1+x)/(1-x)) ∧
    scale*log ((1+x)/(1-x)) ≤ (raw a b:ℝ)+100 := by
  intro x
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have h1 : x ≤ 1/3 := by
    dsimp [x]; rw [div_le_iff₀ (by positivity)]
    linarith [show (3:ℝ)*a ≤ b by exact_mod_cast small]
  have hx : x < 1 := by linarith
  let A := fun i : ℕ => ((2*iter a b i/(2*i+1):ℕ):ℝ)
  let B := fun i : ℕ => x^(2*i+1)/(2*(i:ℝ)+1)
  have pair (i : ℕ) : A i ≤ 2*scale*B i ∧ 2*scale*B i ≤ A i + 4 := by
    have H := floor_pair (2*iter a b i) (2*i+1) (by omega)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at H
    obtain ⟨hl,hu⟩ := iter_error a b hb small i
    change (iter a b i:ℝ) ≤ scale*x^(2*i+1) at hl
    change (scale:ℝ)*x^(2*i+1) ≤ (iter a b i:ℝ)+9/8 at hu
    unfold A B
    rw [← mul_div_assoc]
    constructor
    · exact H.1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · apply le_trans _ (add_le_add_left H.2 3 |>.trans (by linarith))
      rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
  have eq : (raw a b:ℝ) = ∑ i ∈ range 20, A i := by rw [raw,Nat.cast_sum]
  have hl := Finset.sum_le_sum (s:=range 20) (fun i _ => (pair i).1)
  have hu := Finset.sum_le_sum (s:=range 20) (fun i _ => (pair i).2)
  rw [← Finset.mul_sum, ← eq] at hl
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← eq,Finset.sum_const,card_range,nsmul_eq_mul] at hu
  have main : ∑ i ∈ range 20, B i ≤ 1/2 * log ((1+x)/(1-x)) :=
    Real.sum_range_le_log_div h0 hx 20
  have upper : 1/2 * log ((1+x)/(1-x)) ≤ ∑ i ∈ range 20, B i + x^41/(1-x^2) :=
    Real.log_div_le_sum_range_add h0 hx 20
  have hx2 := pow_le_pow_left₀ h0 h1 2
  have tail : x^41/(1-x^2) ≤ 1/(2*10^16) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith [pow_le_pow_left₀ h0 h1 41]
  unfold scale at *
  push_cast at *
  constructor <;> linarith only [hl,hu,main,upper,tail]

theorem root_upper {x y : ℝ} {k d : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (test : x^k ≤ y^d) : x^((k:ℝ)/d) ≤ y := by
  have e : (x^((k:ℝ)/d))^d = x^k := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  by_contra! h
  exact (not_lt_of_ge (e.symm ▸ test)) (pow_lt_pow_left₀ h hy hd.ne')

end ABC3.Logarithms

