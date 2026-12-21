import ABC3.Directed
namespace ABC3.Directed
open ABC3.Logarithms Finset Real

/-- Same arithmetic as raw, traversing the odd powers only once. -/
def oddTerms (A B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, i, x => 2*x/(2*i+1)+oddTerms A B k (i+1) (x*A/B)

theorem oddTerms_eq (a b k i : ℕ) :
    oddTerms (a^2) (b^2) k i (iter a b i) =
    ∑ j ∈ range k, 2*iter a b (i+j)/(2*(i+j)+1) := by
  induction k generalizing i with
  | zero => simp [oddTerms]
  | succ k ih =>
    rw [oddTerms,← show iter a b (i+1) = iter a b i * (a^2) / (b^2) by rfl, ih,sum_range_succ',add_zero,add_comm]
    simp only [add_right_comm i 1,add_assoc]

def quick (a b : ℕ) := oddTerms (a^2) (b^2) 20 0 (scale*a/b)
def fastUp (a b : ℕ) :=
  let k := (a/b).log2
  let d := 2^k*b
  let q := quick (a-d) (a+d)
  add (times two k) ⟨q,(q:ℤ)+100⟩
def fastLog (a b : ℕ) := if a < b then neg (fastUp b a) else fastUp a b

theorem quick_eq (a b : ℕ) : quick a b = raw a b := by
  change oddTerms (a^2) (b^2) 20 0 (iter a b 0) = _
  rw [oddTerms_eq]
  unfold raw
  apply Finset.sum_congr rfl
  intro j _
  rw [zero_add]

theorem fast_eq (a b : ℕ) : fastLog a b=logQ a b := by
  have f : fastUp = logUp := by
    funext x y
    unfold fastUp logUp segment
    dsimp only
    rw [quick_eq]
  rw [fastLog,f,logQ]

theorem has_fast {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (fastLog a b).has (log ((a:ℝ)/b)) := by rw [fast_eq];exact has_logQ ha hb

end ABC3.Directed

