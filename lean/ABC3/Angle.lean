import ABC3.Core

namespace ABC3

def edge (i : ℕ) : ℕ :=
  if i < 12 then [0,1,2^80,2^112,2^128,2^136,2^144,2^148,2^150,2^152,2^154,2^155][i]?.getD 0
  else (i-8)*2^154

def cell (t : Triple) (i : ℕ) : Prop :=
  edge i * t.c ≤ 2^160*t.a ∧ 2^160*t.a ≤ edge (i+1) * t.c

theorem locate (t : Triple) {l u : ℕ} (hlt : l < u)
    (lo : edge l * t.c ≤ 2^160*t.a) (hi : 2^160*t.a ≤ edge u * t.c) :
    ∃ i, l ≤ i ∧ i < u ∧ cell t i := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : edge u * t.c ≤ 2^160*t.a
    · exact ⟨u,by omega,by omega,h,hi⟩
    · have : l < u := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with e|e
        · exact e
        · exact (h (e ▸ lo)).elim
      obtain ⟨i,hi',hi'',c⟩ := ih this (le_of_not_ge h)
      exact ⟨i,hi',by omega,c⟩

theorem locate_0 (t : Triple) (h : 2^24*t.a ≤ t.c) : ∃ i, 0 ≤ i ∧ i < 5 ∧ cell t i := by
  apply locate t (by decide)
  · simp [edge]
  · rw [show edge 5 = 2^136 by decide +kernel]; omega

theorem locate_1 (t : Triple) (h : t.c ≤ 2^24*t.a) (u : 32*t.a ≤ 3*t.c) :
    ∃ i, 5 ≤ i ∧ i < 14 ∧ cell t i := by
  apply locate t (by decide)
  · rw [show edge 5 = 2^136 by decide +kernel]; omega
  · rw [show edge 14 = 6*2^154 by decide +kernel]; omega

theorem locate_2 (t : Triple) (h : 3*t.c ≤ 32*t.a) (u : 64*t.a ≤ 7*t.c) : cell t 14 := by
  rw [cell, show edge 14 = 6*2^154 by decide +kernel, show edge (14+1) = 7*2^154 by decide +kernel]
  omega

theorem locate_3 (t : Triple) (h : 7*t.c ≤ 64*t.a) : ∃ i, 15 ≤ i ∧ i < 40 ∧ cell t i := by
  apply locate t (by decide)
  · rw [show edge 15 = 7*2^154 by decide +kernel]; omega
  · rw [show edge 40 = 2^159 by decide +kernel]
    have := t.hab; have := t.add; omega
end ABC3

