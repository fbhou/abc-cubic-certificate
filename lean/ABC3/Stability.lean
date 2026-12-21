import ABC3.Core
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ABC3
open Real
namespace Stability

theorem log12 : log 12 ≤ 4 * log 2 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 12) (by norm_num : (12:ℝ) ≤ 2^4)
  rw [log_pow] at h
  norm_num at h
  exact h

end Stability
end ABC3
