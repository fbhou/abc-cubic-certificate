import ABC3.SieveComplete
import ABC3.Below36

namespace ABC3
open UniqueFactorizationMonoid

/-- Strict cubic abc for a primitive triple in ascending order, conditional
on the degree two specialization of the independent-orders theorem. -/
theorem cubic_sorted (spectral : Twelve.H.SpectralInequality) (t : Triple) :
    t.Cubic := by
  by_cases low : t.c < 2^36
  · exact (below36 t low).cubic
  by_cases high : 2^215 ≤ t.c
  · exact Twelve.upper spectral.orders high
  exact Sieve.complete (Twelve.bounds spectral.orders (le_of_not_gt low))
    (le_of_not_gt low) (lt_of_not_ge high)

/-- The only input besides positivity, addition and coprimality is the
external spectral inequality. There is no height cutoff or sorting condition. -/
theorem abc_cubic (spectral : Twelve.H.SpectralInequality)
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hs : a+b=c) (cop : a.Coprime b) :
    c < (radical (a*b*c) : ℕ)^3 := by
  rcases le_total a b with h|h
  · exact cubic_sorted spectral ⟨a,b,c,ha,h,hs,cop⟩
  · rw [Nat.mul_comm a b]
    exact cubic_sorted spectral ⟨b,a,c,hb,h,(Nat.add_comm b a).trans hs,cop.symm⟩

theorem abc_cubic_real (spectral : Twelve.H.SpectralInequality)
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hs : a+b=c) (cop : a.Coprime b) :
    (c:ℝ) < ((radical (a*b*c):ℕ):ℝ)^((3:ℝ)) := by
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast abc_cubic spectral ha hb hs cop

/-- Explicitly quantified version of the natural-number inequality. -/
def CubicClaim : Prop :=
  ∀ a b c : ℕ, 0<a → 0<b → a+b=c → a.Coprime b → c < (radical (a*b*c) : ℕ)^3

theorem cubic_claim (spectral : Twelve.H.SpectralInequality) : CubicClaim :=
  fun _ _ _ => abc_cubic spectral

end ABC3



