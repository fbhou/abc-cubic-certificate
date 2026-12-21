import ABC3.Pivots
namespace ABC3.Period
def pivot (t x : ℚ) := min (x/2) (t-x/2)

def isolated (n : ℕ) (t x r u : ℚ) :=
  (n:ℚ)*pivot t x + relativeLoss n |t-x| r u

namespace Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {f g y : R} {pre : R → R → Prop}
  {a b c x α q t δ w : ℚ} {s : ℕ → ℚ} {n : ℕ}

theorem weighted_val (P : Slot R K) (x : ℚ) (e : P.ord y = t) :
    P.ord (P.T (-(x/2))*y) = ((t-x/2:ℚ):WithTop ℚ) := by
  rw [ord_mul,ord_bracket,e,← WithTop.coe_add]
  congr 1; ring

theorem Reads.pivot_le (hn : Normal n)
    (r : P.Reads pre (P.T (x/2)) (P.T (-(x/2))*y) n s)
    (ey : P.ord y = t) : Period.pivot t x ≤ s 0 :=
  r.first hn.1 (P.ord_bracket _).ge (P.weighted_val x ey).ge

theorem Depth.of_first (hf : P.ord f = a) (hg : P.ord g = b)
    (deep : ∀ X Y, X ∈ P.S → Y ∈ P.S → pre X Y → P.At (α+(b-a)) X) :
    P.Depth pre f g α := by
  intro X Y hx hy hp he
  have h := (show P.At a f from hf.ge).mul (deep X Y hx hy hp)
  rw [show a+(α+(b-a))=b+α by ring] at h
  have e : P.θ (-(f*X)) = P.θ (g*Y) := by
    rw [map_add] at he
    exact (map_neg P.θ _).trans (neg_eq_of_add_eq_zero_right he)
  have h' : P.At (b+α) (-(f*X)) := by rw [At,ord_neg]; exact h
  simpa using ((h'.congr e).of_mul hg)

theorem Reads.weighted (H : P.Full) (hn : Normal n)
    (r : P.Reads pre (P.T (x/2)) (P.T (-(x/2))*y) n s)
    (hy : P.Jet y t (t-b) (t-c)) (ey : P.ord y = t)
    (hb : 0 ≤ b) (hc : 2*b ≤ c) (ha : 0 ≤ α)
    (low : ∀ X Y, X ∈ P.S → Y ∈ P.S → pre X Y → P.At (α+max 0 (t-x)) X)
    (gain : pivot t x + δ ≤ s 0) :
    (n:ℚ)*pivot t x + δ + loss n (|t-x|-b) (|t-x|-c) α ≤ amount n s := by
  rcases le_total x t with h|h
  · have eq : pivot t x = x/2 := min_eq_left (by linarith)
    rw [eq] at gain ⊢
    have hy' : P.Jet (P.T (-x)*y) 0 (|t-x|-b) (|t-x|-c) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ t-x)]
      exact (hy.scale (-x)).weaken (by linarith) (by linarith) (by linarith)
    refine r.bound hn H (P.ord_bracket _) ?_ hy' ha ?_ gain
    · rw [← mul_assoc,← P.Tadd,show x/2 + -x = -(x/2) by ring,sub_self]
      exact dvd_zero _
    · apply Depth.of_first (P.ord_bracket _) (P.weighted_val x ey)
      intro X Y hX hY hp
      exact (low X Y hX hY hp).weaken (by linarith [le_max_right 0 (t-x)])
  · have eq : pivot t x = t-x/2 := min_eq_right (by linarith)
    rw [eq] at gain ⊢
    obtain ⟨z,hz,inv⟩ := hy.reciprocal hb hc ey
    have hz' : P.Jet (P.T x*z) 0 (|t-x|-b) (|t-x|-c) := by
      rw [abs_of_nonpos (by linarith : t-x ≤ 0)]
      exact (hz.scale x).weaken (by linarith) (by linarith) (by linarith)
    refine r.symm.bound hn H (P.weighted_val x ey) ?_ hz' ha ?_ gain
    · convert dvd_mul_of_dvd_right inv (P.T (x/2)) using 1
      rw [show P.T (-(x/2))*y*(P.T x*z) = (P.T (-(x/2))*P.T x)*(y*z) by ring,
        ← P.Tadd,show -(x/2)+x=x/2 by ring]
      ring
    · intro X Y hX hY hp _
      exact (low Y X hY hX hp).weaken (by linarith [le_max_left 0 (t-x)])

theorem Reads.isolated (H : P.Full) (hn : Normal n)
    (r : P.Reads pre (P.T (x/2)) (P.T (-(x/2))*y) n s)
    (hy : P.Jet y t (t-b) (t-c)) (ey : P.ord y = t)
    (hb : 0 ≤ b) (hc : 2*b ≤ c) (gain : pivot t x + δ ≤ s 0) :
    Period.isolated n t x b c + δ ≤ amount n s := by
  have est : (n:ℚ)*Period.pivot t x + δ + loss n (|t-x|-b) (|t-x|-c) 0 ≤ amount n s := by
    rcases le_total x t with h|h
    · have eq : Period.pivot t x = x/2 := min_eq_left (by linarith)
      rw [eq] at gain ⊢
      have hy' : P.Jet (P.T (-x)*y) 0 (|t-x|-b) (|t-x|-c) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ t-x)]
        exact (hy.scale (-x)).weaken (by linarith) (by linarith) (by linarith)
      refine r.bound hn H (P.ord_bracket _) ?_ hy' le_rfl (P.depth_zero _ _ _) gain
      rw [← mul_assoc,← P.Tadd,show x/2 + -x = -(x/2) by ring,sub_self]
      exact dvd_zero _
    · exact r.weighted H hn hy ey hb hc le_rfl
        (fun X _ hX _ _ => (integral_at hX).weaken (by rw [max_eq_left (by linarith : t-x ≤ 0)];linarith)) gain
  rw [Period.isolated,relative hn (abs_nonneg _) hb hc]
  linarith


theorem Reads.central_gain (H : P.Full) (hn : Normal n) (h2 : 2 ≤ n)
    (r : P.Reads pre (P.T (x/2)) (P.T (-(x/2))*y) n s)
    (hy : P.Jet y t (t-b) (t-c)) (ey : P.ord y = t)
    (hb : 0 ≤ b) (hc : 2*b ≤ c)
    (low : ∀ X Y, X ∈ P.S → Y ∈ P.S → pre X Y → P.At (min a (max 0 (q*t-x))) X)
    (gain : pivot t x + δ ≤ s 0) :
    Period.isolated n t x b c + δ + max 0 (min (min a ((q-1)*t)) b - |t-x|) ≤ amount n s := by
  let D := min (min a ((q-1)*t)) b
  change Period.isolated n t x b c + δ + max 0 (D - |t-x|) ≤ _
  by_cases hv : D ≤ |t-x|
  · rw [max_eq_left (by linarith : D-|t-x| ≤ 0),add_zero]
    exact r.isolated H hn hy ey hb hc gain
  rw [max_eq_right (by linarith : 0 ≤ D-|t-x|)]
  have d1 : D ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : D ≤ (q-1)*t := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : D ≤ b := min_le_right _ _
  let α := D - |t-x|
  have hα : 0 ≤ α := by unfold α; linarith
  have bound : α + max 0 (t-x) ≤ min a (max 0 (q*t-x)) := by
    have ep := le_abs_self (t-x)
    have en := neg_le_abs (t-x)
    apply le_min
    · unfold α
      rcases le_total 0 (t-x) with h|h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [abs_nonneg (t-x)]
    · refine le_trans ?_ (le_max_right _ _)
      unfold α
      rcases le_total 0 (t-x) with h|h
      · rw [max_eq_right h];linarith [abs_nonneg (t-x)]
      · rw [max_eq_left h];linarith
  have est := r.weighted H hn hy ey hb hc hα
    (fun X Y hX hY hp => (low X Y hX hY hp).weaken bound) gain
  have h := central hn h2 (abs_nonneg (t-x)) hα (show |t-x|+α ≤ b by unfold α;linarith) hc
  rw [← h] at est
  unfold Period.isolated
  unfold α at est
  linarith

/-- The exceptional unramified triple reading of depth one, where the
two higher coefficients are integral. -/
theorem Reads.shallow (H : P.Full)
    (r : P.Reads pre (P.T (x/2)) (P.T (-(x/2))*y) 3 s)
    (hy : P.Jet y 1 0 0) (ey : P.ord y = 1)
    (hx : 0 ≤ x) (u : x ≤ 1) :
    -(x/2) ≤ amount 3 s := by
  have a : P.Jet (P.T (-x)*y) 0 (-x) (-x) :=
    (hy.scale (-x)).weaken (by linarith) (by linarith) (by linarith)
  have h : P.η^3 ∣ P.T (-(x/2))*y - P.T (x/2)*(P.T (-x)*y) := by
    rw [← mul_assoc,← P.Tadd,show x/2 + -x = -(x/2) by ring,sub_self]
    exact dvd_zero _
  have b : P.At (x/2) (P.T (-(x/2))*y) :=
    (show P.At (1-x/2) _ from (P.weighted_val x ey).ge).weaken (by linarith)
  have k := r.single (by unfold Normal;decide) H (P.ord_bracket _) h a b
  norm_num only [loss,OfNat.ofNat_ne_one,show ¬(3:ℕ)=2 by decide,ite_false,add_zero,Nat.cast_ofNat] at k
  have hh : -(2*x) ≤ min (min 0 (-x)) (min (2*(-x)) (-x)) :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  linarith
end Slot
end ABC3.Period


