import ABC3.Pairs36_0
import ABC3.Pairs36_1
import ABC3.Pairs36_2
import ABC3.Pairs36_3
import ABC3.Pairs36_4
import ABC3.Pairs36_5
import ABC3.Pairs36_6
namespace ABC3
set_option maxRecDepth 8192
theorem below36 (t : Triple) (hc : t.c < 2^36) : t.Good := by
  refine Small.sound (n:=36) (M:=21618) (rMax:=27) (by decide +kernel) (by decide +kernel) ?_ t hc
  unfold Small.run
  refine List.all_eq_true.mpr ?_
  intro r hr
  rw [Bool.or_eq_true]
  rw [List.mem_range] at hr
  have aux (z : ℕ) (H : (List.range (Nat.sqrt (21618/z)+1)).all (Fast.cell 36 21618 z)) : (List.range (Nat.sqrt (21618/z)+1)).all (Small.cell 36 21618 z) := List.all_eq_true.mpr fun t ht => Fast.cell_sound (List.all_eq_true.mp H t ht)
  interval_cases r
  · exact Or.inl rfl
  · exact Or.inr (aux _ band36_1)
  · exact Or.inr (aux _ band36_2)
  · exact Or.inr (aux _ band36_3)
  · exact Or.inr (aux _ band36_4)
  · exact Or.inr (aux _ band36_5)
  · exact Or.inr (aux _ band36_6)
  · exact Or.inr (aux _ band36_7)
  · exact Or.inr (aux _ band36_8)
  · exact Or.inr (aux _ band36_9)
  · exact Or.inr (aux _ band36_10)
  · exact Or.inr (aux _ band36_11)
  · exact Or.inr (aux _ band36_12)
  · exact Or.inr (aux _ band36_13)
  · exact Or.inr (aux _ band36_14)
  · exact Or.inr (aux _ band36_15)
  · exact Or.inr (aux _ band36_16)
  · exact Or.inr (aux _ band36_17)
  · exact Or.inr (aux _ band36_18)
  · exact Or.inr (aux _ band36_19)
  · exact Or.inr (aux _ band36_20)
  · exact Or.inr (aux _ band36_21)
  · exact Or.inr (aux _ band36_22)
  · exact Or.inr (aux _ band36_23)
  · exact Or.inr (aux _ band36_24)
  · exact Or.inr (aux _ band36_25)
  · exact Or.inr (aux _ band36_26)
  · exact Or.inr (aux _ band36_27)
end ABC3
