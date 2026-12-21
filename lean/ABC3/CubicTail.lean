import ABC3.Mix
namespace ABC3.Triple

def Cubic (t : Triple) := t.c < t.R^3

theorem cubic_bad {t : Triple} : ¬t.Cubic ↔ 3*bits t.R ≤ bits t.c := by
  rw [Cubic,not_lt,← bits_le_iff (pow_pos t.rpos 3) t.hc,bits_pow];norm_num

theorem Good.cubic {t : Triple} (h : t.Good) : t.Cubic := by
  by_contra b
  have u := cubic_bad.mp b
  exact (t.bad_iff.mpr (by linarith [bits_nonneg t.rpos])) h

end ABC3.Triple

namespace ABC3.TailRow
open UniqueFactorizationMonoid
def cubicValid (r : TailRow) : Bool :=
  let slope := 3*r.drift+(r.w:ℤ)
  decide (5*r.L < 716 ∧ r.e.e3 ≤ 0 ∧ r.e.e5 ≤ 0 ∧ r.e.e7 ≤ 0 ∧ slope ≤ 0 ∧
    3*r.fee + 215*slope < 3*(r.e.sum + r.ba + r.bb + r.bc)) &&
  r.a.check r.e r.ba (716-5*r.L) &&
  r.b.check r.e r.bb 711 &&
  r.c.check r.e r.bc 716


theorem cubic_reject {r : TailRow} {t : Triple} (cert : r.cubicValid) (sp : r.bound t)
    (high : 215 ≤ bits t.c) (ratio : r.ba = 0 ∨ t.c ≤ 2^r.L * t.a) : t.Cubic := by
  simp only [cubicValid,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨hL,e3,e5,e7,slope,slack⟩,A⟩,B⟩,C⟩ := cert
  by_contra bad
  have rad := Triple.cubic_bad.mp bad
  have sum := t.splitBits
  have ha := bits_nonneg (Nat.radical_pos t.a)
  have hb := bits_nonneg (Nat.radical_pos t.b)
  have hc := bits_nonneg (Nat.radical_pos t.c)
  have ca := Column.lower A (by omega) r.w t.ha (by
    rcases ratio with h|h
    · exact Or.inl h
    right
    have aux := bits_mono t.hc h
    rw [bits_mul (by positivity) t.ha, bits_pow,bits_two] at aux
    rw [Nat.cast_sub hL.le]
    push_cast
    linarith)
  have cb := Column.lower B (by decide) r.w t.hb (Or.inr (by
    have aux := bits_mono t.hc t.twice
    rw [bits_mul (by decide) t.hb, bits_two] at aux
    push_cast
    linarith))
  have cc := Column.lower C (by decide) r.w t.hc (Or.inr (by push_cast; linarith))
  have fees : ((r.e.sum : ℤ) : ℝ) ≤
      (∑ p ∈ t.a.primeFactors, r.e.atPrime p) + (∑ p ∈ t.b.primeFactors, r.e.atPrime p) +
      (∑ p ∈ t.c.primeFactors, r.e.atPrime p) := by
    simp only [Reserves.sum, Int.cast_add]
    exact reserve_lower t _ _ _ _ e3 e5 e7
  have adjust := mul_le_mul_of_nonneg_left rad (Nat.cast_nonneg (α:=ℝ) r.w)
  rw [sum] at adjust
  have sl : (3:ℝ)*r.drift + r.w ≤ 0 := by exact_mod_cast slope
  have gap : (3:ℝ)*r.fee + 215*(3*r.drift+r.w) <
      3*((r.e.sum:ℝ)+r.ba+r.bb+r.bc) := by exact_mod_cast slack
  unfold bound at sp
  have fall := mul_le_mul_of_nonpos_left high sl
  linarith only [fall, gap, fees, ca, cb, cc, sp, adjust]


end ABC3.TailRow

