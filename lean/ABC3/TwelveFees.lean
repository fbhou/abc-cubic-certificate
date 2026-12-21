import ABC3.TwelvePriceB
import ABC3.TwelvePriceC
import ABC3.TwelvePriceX
import ABC3.TwelvePriceS
import ABC3.TwelvePriceD
namespace ABC3.Twelve.ArchBound
def cap : Test → ℕ → ℤ
  | .B => capB
  | .C => capC
  | .X => capX
  | .S => capS
  | .D => capD

theorem upper (τ : Test) (k : ℕ) (a : τ.start ≤ k) (b : k<τ.stop) : cost τ k ≤ cap τ k := by
  cases τ
  · exact boundB k a b
  · exact boundC k a b
  · exact boundX k a b
  · exact boundS k a b
  · exact boundD k a b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem allFees (τ : Test) : ∀ j : Fin 40,
    τ.start ≤ j.val → j.val < τ.stop → fits τ j.val (cap τ j.val) := by
  cases τ <;> decide +kernel

theorem close {τ : Test} {bonus : ℕ → ℝ}
    (net : ExpenseBound τ.shape bonus) : FeeBounds τ bonus := by
  apply fee_of_check net
  intro k a b
  have c : τ.stop ≤ 40 := by cases τ <;> decide
  exact ⟨_,upper _ k a b,allFees _ ⟨k,b.trans_le c⟩ a b⟩

end ABC3.Twelve.ArchBound

