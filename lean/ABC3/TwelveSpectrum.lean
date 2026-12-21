import ABC3.TwelveEarlier
namespace ABC3.Twelve
open Period
variable {R K : Type} [CommRing R] [Field K]
variable {P : Slot R K} {y : R} {pre : R → R → Prop}
variable {t x z b c α δ : ℚ} {s : ℕ → ℚ} {d : Strip}

theorem pivot_cast (t z : ℚ) (ht : 0 ≤ t) :
    (pivot t (t*z/6) : ℝ) = (t:ℝ)*tent 0 z := by
  unfold pivot tent
  rw [mul_min_of_nonneg _ _ (Rat.cast_nonneg.mpr ht)]
  push_cast
  congr 1 <;> ring

theorem cast_distance (t z : ℚ) (ht : 0 ≤ t) :
    ((|t-t*z/6|:ℚ):ℝ) = (t:ℝ) * |1-z/6| := by
  rw [show t-t*z/6=t*(1-z/6) by ring,abs_mul,abs_of_nonneg ht]
  push_cast
  rfl

theorem loss_cast (t z : ℚ) (ht : 0 ≤ t) (hi : d.i = 0) (ord : Period.Normal d.k) :
    (isolated d.k t (t*z/6) 1 2:ℝ) =
      d.k * ((t:ℝ)*tent d.i z) -
        (if d.k=2 then cusp t 1 z else if d.k=3 then cusp t 2 z else 0) := by
  rw [isolated,Rat.cast_add,Rat.cast_mul,pivot_cast t z ht,hi]
  have negmax (p q : ℝ) : min 0 (p-q) = -max 0 (q-p) := by
    rcases le_total p q with h|h
    · rw [min_eq_right (by linarith : p-q ≤ 0),max_eq_right (by linarith : 0 ≤ q-p)];ring
    · rw [min_eq_left (by linarith : 0 ≤ p-q),max_eq_left (by linarith : q-p ≤ 0),neg_zero]
  unfold relativeLoss
  by_cases hk : d.k = 1
  · simp [hk]
  by_cases hk2 : d.k = 2
  · rw [ite_eq_right hk,ite_eq_left hk2,ite_eq_left hk2]
    rw [Rat.cast_min,Rat.cast_sub,cast_distance _ _ ht]
    push_cast
    rw [negmax,sub_eq_add_neg _ (cusp _ _ _)]
    rfl
  by_cases hk3 : d.k = 3
  · rw [ite_eq_right hk,ite_eq_right hk2,ite_eq_right hk2,ite_eq_left hk3]
    rw [Rat.cast_min,Rat.cast_sub,cast_distance _ _ ht]
    push_cast
    rw [negmax,sub_eq_add_neg _ (cusp _ _ _)]
    rfl
  unfold Period.Normal at ord;omega

/-- An ordinary measured slot with multiple layers. -/
theorem measured_main (H : P.Full) (hn : Period.Normal d.k) (hi : d.i=0)
    (hu : P.Jet y t (t-1) (t-2)) (value : P.ord y = t)
    (shallow : t = 1 → P.Jet y 1 0 0)
    (read : P.Reads pre (P.T (t*z/6/2)) (P.T (-(t*z/6/2))*y) d.k s)
    (ht : 0 ≤ t) (hz : 0 ≤ z) :
    d.k * ((t:ℝ)*tent d.i z) - missing t d z ≤ (amount d.k s : ℝ) := by
  have h := read.isolated H hn hu value (by norm_num) (by norm_num)
    (δ:=0) (by simpa using read.pivot_le hn value)
  rw [add_zero] at h
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  rw [loss_cast _ _ ht hi hn] at h'
  unfold missing
  by_cases h3 : d.k=3
  · rw [h3] at h' ⊢
    simp only [show ¬(3:ℕ)=2 by decide,ite_false,ite_true] at h' ⊢
    split
    next e =>
      have e' : t=1 := by exact_mod_cast e
      by_cases h15 : z ≤ 6
      · subst t
        rw [h3] at read
        have g := read.shallow H (shallow rfl) value (by linarith) (by linarith)
        have gc := (Rat.cast_le (K:=ℝ)).mpr g
        have a : (0:ℝ) ≤ z := by exact_mod_cast hz
        have b : (z:ℝ) ≤ 6 := by exact_mod_cast h15
        simp only [hi,tent,clipped,cusp]
        push_cast at gc ⊢
        rw [min_eq_left (by linarith : (z:ℝ)/12 ≤ 2*0+1-z/12),
          abs_of_nonneg (by linarith : 0 ≤ 1-(z:ℝ)/6),
          max_eq_right (by linarith : 0 ≤ 1-(z:ℝ)/6),
          max_eq_right (by linarith : 0 ≤ 2-1*(1-(z:ℝ)/6))]
        linarith
      · have b : (6:ℝ) < z := by exact_mod_cast (not_le.mp h15)
        rw [clipped,max_eq_left (by linarith : 1-(z:ℝ)/6 ≤ 0),sub_zero]
        exact h'
    next => simpa using h'
  · simp only [h3,ite_false,ite_apply] at h' ⊢
    exact h'

theorem measured_single {f g : R} (z t : ℚ) (ht : 0 ≤ t) (hn : d.k=1)
    (read : P.Reads pre (P.T (t*z/6/2)*f) (P.T (-(t*z/6/2))*g) d.k s)
    (a : P.At 0 f) (b : P.At (((2*d.i+1:ℕ):ℚ)*t) g) :
    d.k * ((t:ℝ)*tent d.i z) - missing t d z ≤ (amount d.k s : ℝ) := by
  have h := read.first (by omega)
    ((P.fil_bracket (t*z/6/2)).atLeast.mul a) ((P.fil_bracket (-(t*z/6/2))).atLeast.mul b)
  rw [missing,hn,amount,ite_eq_left rfl]
  norm_num
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  rw [tent,mul_min_of_nonneg _ _ (Rat.cast_nonneg.mpr ht)]
  convert hh using 2 <;> ring

end ABC3.Twelve

namespace ABC3.Twelve
open Real Period MeasureTheory
noncomputable section

def volume (P : Profile) (f : Strip → ℝ → ℝ) :=
  (P.all.map fun d => area d.lower d.upper (f d)).sum

def measured (t : ℝ) (d : Strip) (z : ℝ) := d.k*(t*tent d.i z) - missing t d z

def Leg.depth (l : Leg) (m : ℕ) : ℚ := (l.q m:ℚ)/2
def Leg.poleDepth (l : Leg) (m : ℕ) : ℚ := (l.h m:ℚ)/12

def Leg.ordinary (l : Leg) (m : ℕ) (d : Strip) (z : ℝ) :=
  if l.active then measured (l.depth m) d z else Profile.silent (l.poleDepth m) d

def Leg.charge (l : Leg) (m : ℕ) : ℝ :=
  if l.active then (l.depth m:ℝ)*(2*log 2/12) else 0

theorem Leg.zero_bound {R K : Type} [CommRing R] [Field K]
    {P : Slot R K} {pre : R → R → Prop} {s : ℕ → ℚ} {y : R} {t : ℚ} {d : Strip}
    (H : P.Full) (hn : Period.Normal d.k) (ht : 0 ≤ t)
    (r : P.Reads pre 1 y d.k s) (hy : P.Jet y 0 (t-1) (t-2)) :
    Profile.silent t d ≤ (amount d.k s : ℝ) := by
  have h := r.single hn H (q:=0) (by simp) (by simp) hy hy.constant
  have le : t-2 ≤ 2*(t-1) := by linarith
  have le' : t-2 ≤ t-1 := by linarith
  simp only [loss,mul_zero,zero_add,add_zero,min_eq_right le] at h
  rcases cases_order hn with k|k|k
  · rw [k] at h
    norm_num at h
    simpa [Profile.silent,k] using (Rat.cast_le (K:=ℝ)).mpr h
  · rw [k] at h
    simp only [show ¬ (2:ℕ)=1 by decide, ite_false,ite_true] at h
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    simpa [Profile.silent,k] using h'
  · rw [k] at h
    norm_num only [ite_false,show ¬ (3:ℕ)=1 by decide,show ¬ (3:ℕ)=2 by decide,
      min_assoc,min_eq_right le'] at h
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    simpa [Profile.silent,k] using h'

theorem Leg.continuous_ordinary (l : Leg) (m : ℕ) (d : Strip) : Continuous (l.ordinary m d) := by
  by_cases h : l.active
  · have hh : Continuous (fun z : ℝ => (d.k:ℝ)*((l.depth m:ℝ)*tent d.i z)) := by
      unfold tent
      fun_prop
    have eq : l.ordinary m d = measured (l.depth m) d := by funext z; simp [ordinary,h]
    rw [eq]
    exact hh.sub (cont_missing _ _)
  · have eq : l.ordinary m d = fun _ => Profile.silent (l.poleDepth m) d := by funext z; simp [ordinary,h]
    rw [eq]
    exact continuous_const

theorem volume_measured (P : Profile) {t : ℝ} (ht : 0 < t) :
    volume P (measured t) = t*(P.mu + 2*log 2/12) - lossCost t P.V P.W := by
  have e : (P.all.map fun d => area d.lower d.upper (measured t d)) =
      P.all.map (fun d => t*d.ref - mainLoss t d) := by
    refine List.map_congr_left ?_
    intro d hd
    have hl := (P.band_info d hd).1
    have hu := (P.band_info d hd).2.1
    have a : 0 < d.lower := by unfold Strip.lower;positivity
    have b : 0 < d.upper := by unfold Strip.upper;have := hl.trans hu;positivity
    unfold measured
    rw [area.sub a b (by unfold tent;fun_prop) (cont_missing _ _),
      area.scale,area.scale,lost t a b,← area.tent_eq hl hu.le]
    ring
  rw [volume,e,Profile.mu,sub_add_cancel,← P.loss_sum ht,← List.sum_map_mul_left]
  have aux (l : List Strip) : (l.map fun d => t*d.ref - mainLoss t d).sum =
      (l.map fun d => t*d.ref).sum - (l.map (mainLoss t)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih];ring
  exact aux _

theorem volume_pole (P : Profile) (h : ℝ) :
    volume P (fun d _ => Profile.silent h d) = P.inactive h := by
  rw [← P.silent_sum h,volume]
  congr 1
  refine List.map_congr_left ?_
  intro d hd
  have hl := (P.band_info d hd).1
  have hw := hl.trans (P.band_info d hd).2.1
  rw [area.const (by unfold Strip.lower;positivity) (by unfold Strip.upper;positivity)]
  unfold Strip.lower Strip.upper Profile.noWeight
  rw [one_div,one_div,inv_div,inv_div,mul_comm]

theorem ordinary_cost (P : Profile) (l : Leg) {m : ℕ} (hm : 0 < m) :
    volume P (l.ordinary m) - l.charge m = l.refSlope P * m + l.rate P m := by
  have t : 0 < (l.depth m:ℝ) := by
    have := l.q_pos hm
    unfold Leg.depth
    positivity
  cases act : l.active
  · have eq : l.ordinary m = fun d _ => Profile.silent (l.poleDepth m) d := by
      funext d z;rw [Leg.ordinary, act];rfl
    rw [eq,volume_pole,Leg.charge,Leg.rate]
    have e : l.refSlope P = 0 := by cases l <;> simp_all [Leg.active,Leg.refSlope]
    simp only [e,act,Bool.false_eq_true,ite_false,Leg.poleDepth,sub_zero,zero_mul,zero_add]
    push_cast; rfl
  · have eq : l.ordinary m = measured (l.depth m) := by funext d z;rw [Leg.ordinary,act];rfl
    rw [eq,volume_measured P t,Leg.charge,Leg.rate]
    have e : l.refSlope P * m = l.depth m * P.mu := by
      cases l <;> simp [Leg.active] at act <;> simp [Leg.refSlope, Leg.depth,Leg.q] <;> ring
    rw [e]
    simp only [act,ite_true,Leg.depth]
    push_cast; ring

theorem ordinary_floor (P : Profile) (l : Leg) {p m : ℕ} (hp : 5 ≤ p) (hm : 0 < m) :
    ((baseCol P l).get p m : ℝ) + 1000000 * l.refSlope P * m ≤
    1000000 * (volume P (l.ordinary m) - l.charge m) := by
  rw [ordinary_cost P l hm]
  linarith only [ordinary_bound P l hp hm]

end
end ABC3.Twelve

namespace ABC3.Twelve
open Real
noncomputable section

/-- The two names for the real embeddings in the relative calculation. -/
def names := [1,5]
def Strip.start (d : Strip) : ℚ := d.l/200
def Strip.stop (d : Strip) : ℚ := d.h/200
def Strip.inside (d : Strip) (z : ℚ) := d.start ≤ z ∧ z < d.stop
def Strip.lo (d : Strip) : ℝ := 200/d.h
def Strip.hi (d : Strip) : ℝ := 200/d.l

abbrev Schedule := ℕ → List Strip
namespace Schedule

def pieces (D : Schedule) := names.flatMap D
def good (D : Schedule) : Prop :=
  ∀ j ∈ names, (D j).Pairwise (fun a b => a.h ≤ b.l) ∧
    ∀ a ∈ D j, a.j=j ∧ 1 ≤ a.k ∧ a.k ≤ 3 ∧
      200 ≤ a.l ∧ a.l < a.h ∧ a.h ≤ 409600

def total (D : Schedule) := (D.pieces.map Strip.mass).sum
end Schedule

namespace Profile
theorem pieces (B : Profile) : Schedule.pieces B.bands=B.all := rfl
theorem mass (B : Profile) : Schedule.total B.bands=B.M := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem good (B : Profile) : Schedule.good B.bands := by
  intro j hj
  refine ⟨B.adjacent_order _ hj,?_⟩
  have h : ∀ b : Profile, ∀ a ∈ names, (b.bands a).all (fun d =>
      decide (d.j=a ∧ 1 ≤ d.k ∧ d.k ≤ 3 ∧ 200≤d.l ∧ d.l<d.h ∧ d.h≤409600)) := by
    intro b a ha
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> cases b <;> decide +kernel
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp (h B j hj) a ha)
end Profile

namespace H
/-- H, the archimedean form with envelope equal to the order. Frequencies
are parametrized by their reciprocals, as for Lebesgue measure dR.
The direct rectangles here put the smaller reciprocals first. -/
def gamma := Real.eulerMascheroniConstant + log (2*Real.pi)
def entropy (T : ℝ) := (T*log T-(T-1)*log (T-1))/(T-1)
def parallel (a b c d : ℝ) := ∫ x in a..b, ∫ y in c..d, (y-x)⁻¹
def reflected (a b c d : ℝ) := ∫ x in a..b, ∫ y in c..d, (x+y)⁻¹

def reflection (circle : Bool) (a b : Strip) : ℝ :=
  if circle ∧ a.i=b.i then -1 else 1
def sign (a b : Strip) : ℝ := if a.i=b.i then -1 else 1

def diagonal (circle : Bool) (a : Strip) :=
  (a.k:ℝ)^2/4 * ((a.hi-a.lo)*(entropy (a.hi/a.lo)-gamma) +
    reflection circle a a * reflected a.lo a.hi a.lo a.hi/2)

/-- The bands are sorted by increasing frequency, so b.hi ≤ a.lo. -/
def pair (circle : Bool) (a b : Strip) :=
  (a.k:ℝ)*b.k/4 * (sign a b * parallel b.lo b.hi a.lo a.hi +
    reflection circle a b * reflected b.lo b.hi a.lo a.hi)

def energy (circle : Bool) : List Strip → ℝ
  | [] => 0
  | a::as => diagonal circle a + (as.map (pair circle a)).sum + energy circle as

def infinity (D : Schedule) (circle : Bool) :=
  (names.map (fun j => energy circle (D j))).sum

end H
end
end ABC3.Twelve

