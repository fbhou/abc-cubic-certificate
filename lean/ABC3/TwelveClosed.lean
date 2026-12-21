import ABC3.TwelveBeyond
import ABC3.TwelveExpense

namespace ABC3.Twelve
open FiniteCost
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

theorem closed_table : TableOk := by
  intro B p sp l
  cases B <;> rcases sp with rfl|rfl <;> cases l <;> decide +kernel

theorem closed_local (B : Profile) : LocalBounds B (adjusted B) := by
  intro p hp g h
  by_cases w : 5≤p
  · rw [adjusted,deduction,ite_eq_right (by omega : p≠3),Int.cast_zero,zero_div,sub_zero]
    exact ⟨_,ordinary_closed _ w _ h⟩
  have sp : special p := by rcases small_or_large hp with a|a|a <;> tauto
  rw [adjusted,bonus_small B (by omega),zero_sub,← neg_div]
  cases g with
  | occurs l m => exact local_occurs closed_table sp h
  | extra => exact ⟨0,local_extra sp⟩

def Five (t : Triple) := ∀ τ : Test, ∀ k, τ.uses t k → (extraSource τ.src).estimate k t

theorem bounds (spectral : H.IndependentOrders) {t : Triple} (big : 2^36≤t.c) :
    Five t := fun _ _ use => transfer36 spectral (closed_local _) (fees _) use big

end ABC3.Twelve
