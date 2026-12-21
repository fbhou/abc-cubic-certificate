import ABC3.FastLog
namespace ABC3.Directed

theorem corner {x a b : ℝ} (l : a ≤ x) (h : x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with v|v
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right l v),
    (mul_le_mul_of_nonneg_right h v).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h v),
    (mul_le_mul_of_nonpos_right l v).trans (le_max_left _ _)⟩

def extrema (p q : I) : I :=
  ⟨min (min (q.lo*p.lo) (q.hi*p.lo)) (min (q.lo*p.hi) (q.hi*p.hi)),
   max (max (q.lo*p.lo) (q.hi*p.lo)) (max (q.lo*p.hi) (q.hi*p.hi))⟩

def mul (p q : I) := divide (extrema p q) S

theorem I.has.mul {x y : ℝ} {p q : I} (a : p.has x) (b : q.has y) :
    (Directed.mul p q).has (x*y) := by
  obtain ⟨l,r⟩ := corner a.1 a.2 (S*y)
  have f := corner b.1 b.2 (p.hi:ℝ)
  have g := corner b.1 b.2 (p.lo:ℝ)
  rw [mul_comm (S*y) (p.lo:ℝ)] at g
  rw [mul_comm (S*y) (p.hi:ℝ)] at f
  have h : (extrema p q).has (S*(x*y)) := by
    unfold I.has extrema
    simp only [Int.cast_min,Int.cast_mul,Int.cast_max]
    rw [show S*(S*(x*y))=S*x*(S*y) by ring]
    exact ⟨(min_le_min g.1 f.1).trans l,r.trans (max_le_max g.2 f.2)⟩
  simpa only [Directed.mul,mul_div_cancel_left₀ _ positive.ne'] using
    (h.divide (show 0 < S by norm_num [S,Logarithms.scale]))

end ABC3.Directed

