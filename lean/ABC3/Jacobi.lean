import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace ABC3.Jacobi
noncomputable section
open Set

def energy (k : ℝ) (f g : ℝ → ℝ) (u : ℝ) := k * (f u)^2 + u*(1-u)*(g u)^2

variable {f g j : ℝ → ℝ} {α k : ℝ}

theorem derivative (u : ℝ) (hf : HasDerivAt f (g u) u) (hg : HasDerivAt g (j u) u)
    (de : u*(1-u)*j u + (1+α-2*u)*g u + k*f u = 0) :
    HasDerivAt (energy k f g) ((2*u-1-2*α)*(g u)^2) u := by
  have hu := hasDerivAt_id' u
  have hv := hu.mul ((hasDerivAt_const u (1:ℝ)).sub hu)
  convert ((hf.pow 2).const_mul k).add (hv.mul (hg.pow 2)) using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
    linear_combination -2 * g u * de

theorem endpoints (hf : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u, HasDerivAt g (j u) u)
    (de : ∀ u, u*(1-u)*j u + (1+α-2*u)*g u + k*f u = 0)
    {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    k*(f x)^2 ≤ max (energy k f g a) (energy k f g b) := by
  have d (u : ℝ) := derivative u (hf u) (hg u) (de u)
  have cont : Continuous (energy k f g) := continuous_iff_continuousAt.mpr fun u => (d u).continuousAt
  have hd : Differentiable ℝ (energy k f g) := fun u => (d u).differentiableAt
  have h1 : k*(f x)^2 ≤ energy k f g x := by
    unfold energy
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (ha.trans hx.1)
      (sub_nonneg.mpr (hx.2.trans hb))) (sq_nonneg _))
  refine h1.trans ?_
  rcases le_total (2*x-1-2*α) 0 with h|h
  · have mono : AntitoneOn (energy k f g) (Icc a x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a x) cont.continuousOn hd.differentiableOn
      intro y hy
      have hxy : y ≤ x := (interior_subset hy).2
      rw [(d y).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact (mono (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1).trans (le_max_left _ _)
  · have mono : MonotoneOn (energy k f g) (Icc x b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x b) cont.continuousOn hd.differentiableOn
      intro y hy
      have hxy : x ≤ y := (interior_subset hy).1
      rw [(d y).deriv]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    exact (mono (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2).trans (le_max_right _ _)

end
end ABC3.Jacobi

