import ABC3.TwelveFees
import ABC3.TwelveCost
import ABC3.TwelveOrdinary
namespace ABC3.Twelve
open ABC3.Directed Finset Real
theorem limit_ok (P : Profile) :
    P.scalarLimit-P.bonusLimit+reserve P*11000000000 ≤ ArchBound.room P := by cases P <;> decide +kernel

noncomputable def adjusted (P : Profile) (p : ℕ) := bonus P p - (deduction P p:ℝ)/1000000

theorem log_three_hi : log 3 ≤ 11/10 := by
  have a := (has_logQ (show 0<3 by decide) (show 0<1 by decide)).2
  have u : (logQ 3 1).hi≤11000000000000000 := by decide +kernel
  have b : ((logQ 3 1).hi:ℝ)≤11000000000000000 := by exact_mod_cast u
  norm_num [S,Logarithms.scale] at a; linarith

theorem expenses_closed (P : Profile)
    (upper : P.segmentCost 0 73 ≤ P.scalarLimit)
    (lower : P.bonusLimit ≤ Voucher.totalCash P) : ExpenseBound P (adjusted P) := by
  intro L sub good
  have h : ∑ p∈L, log p * P.localFee p = ∑ p∈network, log p * P.exactCost p := by
    refine Eq.trans (Finset.sum_congr rfl
      (g:=fun p : ℕ => log p * P.exactCost p) (fun p hp => by rw [P.cost_eq (good p hp)])) ?_
    symm
    apply Finset.sum_subset sub
    intro p hp hx
    have g : 72≤p := by
      by_contra! m
      exact hx (mem_filter.mpr ⟨mem_range.mpr (by omega),good p hp⟩)
    rw [Profile.beyond P g,mul_zero]
  have f := le_trans (Int.cast_le.mpr lower) (bonus_sum P L
    (fun n hn m => sub (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)))
  have g : S * (∑ p∈network, log p * P.exactCost p) ≤ P.scalarLimit :=
    (P.segment_upper).trans (Int.cast_le.mpr upper)
  have mem : 3∈L := sub (mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩)
  have z : (∑ p∈L, log p*((deduction P p:ℝ)/1000000)) = log 3*(reserve P/1000000:ℝ) := by
    rw [Finset.sum_eq_single_of_mem 3 mem]
    · simp [deduction]
    intro p _ ne
    simp [deduction,ne]
  have q : (S:ℝ)*(log 3*(reserve P/1000000:ℝ)) ≤ (reserve P:ℝ)*11000000000 := by
    have r : (0:ℝ)≤reserve P := by cases P <;> norm_num [reserve]
    norm_num [S,Logarithms.scale]
    linarith only [mul_le_mul_of_nonneg_right log_three_hi r]
  simp only [expenses,adjusted,mul_sub,Finset.sum_sub_distrib,h,z]
  have e : (P.scalarLimit:ℝ)-P.bonusLimit+(reserve P:ℝ)*11000000000≤ArchBound.room P := by
    exact_mod_cast limit_ok P
  linarith only [e,f,g,q]
end ABC3.Twelve

namespace ABC3.Twelve
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem paid_budget (P : Profile) : ExpenseBound P (adjusted P) := by
  exact expenses_closed P (P.paidGlobal) (by cases P <;> decide +kernel)

theorem fees (τ : Test) : FeeBounds τ (adjusted τ.shape) :=
  ArchBound.close (paid_budget τ.shape)
end ABC3.Twelve

