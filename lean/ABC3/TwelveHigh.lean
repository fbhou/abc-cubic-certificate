import ABC3.TwelveTail0
import ABC3.TwelveTail1

namespace ABC3.Twelve
open Tail

/-- The same degree twelve profiles also suffice for the whole infinite tail. -/
theorem upper_of_five {t : Triple} (big : 2^215 ≤ t.c) (h : Five t) : t.Cubic := by
  have hi : 215 ≤ bits t.c := by
    have a := bits_mono (by positivity) big
    rw [bits_pow,bits_two] at a
    norm_num at a
    exact a
  by_cases low : 2^24*t.a ≤ t.c
  · obtain ⟨i,l,u,c⟩ := locate_0 t low
    have q : i<40 := by omega
    have w := h .B i ⟨l,q,c⟩
    exact TailRow.cubic_reject order_ok0 (Mix.apply mix_ok0 l u w
      (h .C i ⟨l,q,c⟩) (h .X i ⟨l,q,c⟩) w) hi (.inl rfl)
  have z : t.c≤2^24*t.a := le_of_not_ge low
  have a : edge 5*t.c ≤ 2^160*t.a := by
    rw [show edge 5=2^136 by decide +kernel];omega
  have b : 2^160*t.a ≤ edge 40*t.c := by
    rw [show edge 40=2^159 by decide +kernel];have := t.hab;have := t.add;omega
  obtain ⟨i,l,u,c⟩ := locate t (by decide) a b
  have w := h .B i ⟨Nat.zero_le _,u,c⟩
  exact TailRow.cubic_reject order_ok1 (Mix.apply mix_ok1 l u w
    (h .C i ⟨Nat.zero_le _,u,c⟩) (h .X i ⟨Nat.zero_le _,u,c⟩) w) hi (.inr z)

theorem upper (spectral : H.IndependentOrders) {t : Triple} (big : 2^215 ≤ t.c) : t.Cubic :=
  upper_of_five big (bounds spectral
    ((Nat.pow_le_pow_right (by decide) (by decide : 36≤215)).trans big))

end ABC3.Twelve
