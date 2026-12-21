import ABC3.TwelveBands
namespace ABC3.Twelve.Profile
open ABC3.Directed Real
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def muLow : Profile → ℤ | first => 2888794658757244 | second => 2919744800832968
def muHigh : Profile → ℤ | first => 2888794658757649 | second => 2919744800833270
def dLow : Profile → ℤ | first => 2196976970921795 | second => 1987173047500284
def dHigh : Profile → ℤ | first => 2196976970921842 | second => 1987173047500308

theorem first_ref : first.muLow ≤ first.muBox.lo ∧ first.muBox.hi ≤ first.muHigh := by
  decide +kernel
theorem second_ref : second.muLow ≤ second.muBox.lo ∧ second.muBox.hi ≤ second.muHigh := by
  decide +kernel

theorem exact (P : Profile) :
    0 < P.massBox.lo ∧ P.massBox.hi < 2*S ∧ P.dLow ≤ P.dBox.lo ∧
    P.dBox.hi ≤ P.dHigh ∧ P.muLow ≤ P.muBox.lo ∧ P.muBox.hi ≤ P.muHigh := by
  cases P
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,first_ref⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,second_ref⟩

theorem mass_range (P : Profile) : 0 < P.M ∧ P.M < 2 := by
  obtain ⟨a,b,_⟩ := P.exact
  have l := P.mass_enclosure.1
  have h := P.mass_enclosure.2
  have g : (0:ℝ) < P.massBox.lo := by exact_mod_cast a
  have k : (P.massBox.hi:ℝ) < 2*S := by exact_mod_cast b
  exact ⟨pos_of_mul_pos_right (g.trans_le l) positive.le,
    lt_of_mul_lt_mul_left (by linarith only [k,h] : (S:ℝ)*P.M < S*2) positive.le⟩

theorem mu_range (P : Profile) :
    (P.muLow:ℝ) ≤ S * P.mu ∧ S * P.mu ≤ (P.muHigh:ℝ) := by
  obtain ⟨_,_,_,_,a,b⟩ := P.exact
  exact ⟨(Int.cast_le.mpr a).trans P.mu_enclosure.1,P.mu_enclosure.2.trans (Int.cast_le.mpr b)⟩

theorem d_range (P : Profile) :
    (P.dLow:ℝ) ≤ S * P.d ∧ S * P.d ≤ (P.dHigh:ℝ) := by
  obtain ⟨_,_,a,b,_⟩ := P.exact
  exact ⟨(Int.cast_le.mpr a).trans P.d_enclosure.1,P.d_enclosure.2.trans (Int.cast_le.mpr b)⟩

theorem mu_pos (P : Profile) : 0 < P.mu := by
  have h : (0:ℝ) < P.muLow := by cases P <;> norm_num [muLow]
  exact pos_of_mul_pos_right (h.trans_le P.mu_range.1) positive.le

def slope : Profile → ℤ | first => -69181 | second => -93257

theorem slope_budget (P : Profile) : 1000000 * (P.d - P.mu) ≤ P.slope := by
  have l := P.mu_range.1
  have r := P.d_range.2
  cases P <;> norm_num [S,Logarithms.scale,muLow,dHigh,slope] at l r ⊢ <;> linarith

end ABC3.Twelve.Profile

/-! Integration of the order profiles with the spectral measure dz/z². -/
namespace ABC3.Twelve
open Real MeasureTheory Set
noncomputable section

def area (a b : ℝ) (f : ℝ → ℝ) := ∫ z in a..b, f z / z^2
def line (a b A B : ℝ) := A*log (b/a) + B*(1/a - 1/b)
def tent (i : ℕ) (z : ℝ) : ℝ := min (z/12) (2*i+1-z/12)

namespace area
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem integrable (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) :
    IntervalIntegrable (fun z => f z/z^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine hf.continuousOn.div (by fun_prop) ?_
  intro z hz
  have h : 0 < z := (lt_min ha hb).trans_le hz.1
  exact pow_ne_zero _ h.ne'

theorem adjacent (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : Continuous f) :
    area a b f + area b c f = area a c f :=
  intervalIntegral.integral_add_adjacent_intervals (integrable ha hb hf) (integrable hb hc hf)

theorem congr (hab : a ≤ b) (h : ∀ z, a ≤ z → z ≤ b → f z = g z) : area a b f = area a b g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  simp only [h z hz.1 hz.2]

theorem mono (ha : 0 < a) (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, a ≤ z → z ≤ b → f z ≤ g z) : area a b f ≤ area a b g :=
  intervalIntegral.integral_mono_on hab (integrable ha (ha.trans_le hab) hf)
    (integrable ha (ha.trans_le hab) hg) fun z hz =>
      div_le_div_of_nonneg_right (h z hz.1 hz.2) (sq_nonneg z)

theorem add (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (hg : Continuous g) :
    area a b (fun z => f z + g z) = area a b f + area a b g := by
  simp only [area,add_div]
  exact intervalIntegral.integral_add (integrable ha hb hf) (integrable ha hb hg)

theorem sub (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (hg : Continuous g) :
    area a b (fun z => f z - g z) = area a b f - area a b g := by
  simp only [area,sub_div]
  exact intervalIntegral.integral_sub (integrable ha hb hf) (integrable ha hb hg)

theorem scale (k : ℝ) : area a b (fun z => k*f z) = k*area a b f := by
  simp only [area,mul_div_assoc,intervalIntegral.integral_const_mul]

@[simp] theorem self (a : ℝ) (f : ℝ → ℝ) : area a a f = 0 := by simp [area]

theorem affine (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    area a b (fun z => A*z+B) = line a b A B := by
  have h : ∀ z ∈ uIcc a b, HasDerivAt (fun t => A*log t - B*t⁻¹) ((A*z+B)/z^2) z := by
    intro z hz
    have hz' : 0 < z := (lt_min ha hb).trans_le hz.1
    convert ((hasDerivAt_log hz'.ne').const_mul A).sub
      (((hasDerivAt_id' z).inv hz'.ne').const_mul B) using 1
    field_simp
    ring
  rw [area,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (integrable ha hb (by fun_prop)),line,log_div hb.ne' ha.ne']
  simp only [one_div]
  ring

theorem const (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    area a b (fun _ => k) = k*(1/a-1/b) := by
  simpa [line] using affine ha hb 0 k

theorem tent_eq {d : Strip} (hl : 0 < d.l) (hh : d.l ≤ d.h) :
    (d.k:ℝ)*area d.lower d.upper (tent d.i) = d.ref := by
  have a : 0 < d.lower := by unfold Strip.lower;positivity
  have ⟨bl,bh⟩ := Strip.cut_bounds hh
  have b := a.trans_le bl
  have c := b.trans_le bh
  have mp : d.cut = max d.lower (min d.upper d.center) := by
    unfold Strip.cut Strip.pivot Strip.lower Strip.upper Strip.center
    simp only [Nat.cast_max,Nat.cast_min]
    rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 200), max_div_div_right (by norm_num : (0:ℝ) ≤ 200)]
  have left : area d.lower d.cut (tent d.i) = line d.lower d.cut (1/12) 0 := by
    rw [← affine a b]
    by_cases he : d.cut=d.lower
    · rw [he,self,self]
    have hle : d.cut ≤ d.center := by
      have ht := lt_of_le_of_ne bl (Ne.symm he)
      rw [mp] at ht ⊢
      rw [max_eq_right (by grind : d.lower ≤ min d.upper d.center)]
      exact min_le_right _ _
    rw [Strip.center_eq] at hle
    apply congr bl
    intro z _ hz
    unfold tent
    rw [min_eq_left (by linarith : z/12 ≤ 2*d.i+1-z/12)];ring
  have right : area d.cut d.upper (tent d.i) = line d.cut d.upper (-1/12) (2*d.i+1) := by
    rw [← affine b c]
    by_cases he : d.cut=d.upper
    · rw [he,self,self]
    have hge : d.center ≤ d.cut := by
      have ht := lt_of_le_of_ne bh he
      rw [mp] at ht ⊢
      have h : d.center ≤ d.upper := by grind
      rw [min_eq_right h]
      exact le_max_right _ _
    rw [Strip.center_eq] at hge
    apply congr bh
    intro z hz _
    unfold tent
    rw [min_eq_right (by linarith : 2*d.i+1-z/12 ≤ z/12)];ring
  rw [← adjacent a b c (show Continuous (tent d.i) by unfold tent;fun_prop),left,right]
  unfold line Strip.lower Strip.upper Strip.cut Strip.ref
  simp only [div_div_div_cancel_right₀ (by norm_num : (200:ℝ) ≠ 0), one_div, inv_div,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

end area
end
end ABC3.Twelve

namespace ABC3.Twelve
open Real
noncomputable section

def cusp (t u z : ℝ) := max 0 (u-t*|1-z/6|)
def clipped (z : ℝ) := max 0 (1-z/6)

def cuspSum (t u w : ℝ) :=
  let a := min w (6*u/t)
  line (6-a) 6 (t/6) (u-t) + line 6 (6+a) (-t/6) (u+t)
def clipSum (v : ℝ) := line (6-v) 6 (-1/6) 1

theorem cusp_area {t u w : ℝ} (ht : 0 < t) (hu : 0 < u) (hw : 0 < w) (hw' : w < 6) :
    area (6-w) (6+w) (cusp t u) = cuspSum t u w := by
  let a := min w (6*u/t)
  have ha : 0 < a := by dsimp [a]; positivity
  have aw : a ≤ w := min_le_left _ _
  have hm : a*t ≤ 6*u := (le_div_iff₀ ht).mp (min_le_right _ _)
  have f : Continuous (cusp t u) := by unfold cusp;fun_prop
  have lt : 0 < 6-w := by linarith
  have la : 0 < 6-a := by linarith
  have lc : 0 < (6:ℝ) := by norm_num
  have ra : 0 < 6+a := by linarith
  have rt : 0 < 6+w := by linarith
  have el : area (6-w) (6-a) (cusp t u) = 0 := by
    rcases aw.eq_or_lt with h|h
    · rw [h,area.self]
    have eq : a = 6*u/t := (min_eq_right (by unfold a at h;grind : 6*u/t ≤ w))
    have val : a*t = 6*u := (eq_div_iff ht.ne').mp eq
    rw [← show area (6-w) (6-a) (fun _ => 0) = 0 by rw [area.const lt la, zero_mul]]
    refine area.congr (by linarith) (fun z _ hz => ?_)
    unfold cusp
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-z/6),max_eq_left]
    nlinarith
  have er : area (6+a) (6+w) (cusp t u) = 0 := by
    rcases aw.eq_or_lt with h|h
    · rw [h,area.self]
    have eq : a = 6*u/t := (min_eq_right (by unfold a at h;grind : 6*u/t ≤ w))
    have val : a*t = 6*u := (eq_div_iff ht.ne').mp eq
    rw [← show area (6+a) (6+w) (fun _ => 0) = 0 by rw [area.const ra rt, zero_mul]]
    refine area.congr (by linarith) (fun z hz _ => ?_)
    unfold cusp
    rw [abs_of_nonpos (by linarith : 1-z/6 ≤ 0),max_eq_left]
    nlinarith
  have left : area (6-a) 6 (cusp t u) = line (6-a) 6 (t/6) (u-t) := by
    rw [← area.affine la lc]
    refine area.congr (by linarith) (fun z hz h => ?_)
    unfold cusp
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-z/6),max_eq_right]
    · ring
    · nlinarith
  have right : area 6 (6+a) (cusp t u) = line 6 (6+a) (-t/6) (u+t) := by
    rw [← area.affine lc ra]
    refine area.congr (by linarith) (fun z h hz => ?_)
    unfold cusp
    rw [abs_of_nonpos (by linarith : 1-z/6 ≤ 0),max_eq_right]
    · ring
    · nlinarith
  rw [← area.adjacent lt la rt f, ← area.adjacent la ra rt f,
    ← area.adjacent la lc ra f,el,er,left,right,zero_add,add_zero]
  rfl

theorem clip_area {v : ℝ} (hv : 0 < v) (hv' : v < 6) :
    area (6-v) (6+v) clipped = clipSum v := by
  have h : 0 < 6-v := by linarith
  have r : 0 < (6:ℝ) := by norm_num
  have h' : 0 < 6+v := by linarith
  have left : area (6-v) 6 clipped = clipSum v := by
    rw [clipSum, ← area.affine h r]
    refine area.congr (by linarith) (fun z _ hz => ?_)
    rw [clipped,max_eq_right (by linarith : 0 ≤ 1-z/6)]
    ring
  have right : area 6 (6+v) clipped = area 6 (6+v) (fun _ => 0) := by
    refine area.congr (by linarith) (fun z hz _ => ?_)
    rw [clipped,max_eq_left (by linarith : 1-z/6 ≤ 0)]
  rw [← area.adjacent h r h' (show Continuous clipped by unfold clipped;fun_prop),
    left,right,area.const r h',zero_mul,add_zero]

def mainLoss (t : ℝ) (d : Strip) : ℝ :=
  if d.k = 2 then area d.lower d.upper (cusp t 1)
  else if d.k = 3 then area d.lower d.upper (cusp t 2) -
    (if t=1 then area d.lower d.upper clipped else 0)
  else 0

def lossCost (t v w : ℝ) := cuspSum t 1 w - cuspSum t 1 v + cuspSum t 2 v -
  (if t=1 then clipSum v else 0)

theorem loss_three {w v t : ℝ} (hw : 0 < w) (hw' : w < 6) (hv : 0 < v) (hv' : v < 6)
    (ht : 0 < t) :
    area (6-w) (6-v) (cusp t 1) +
      (area (6-v) (6+v) (cusp t 2) - (if t=1 then area (6-v) (6+v) clipped else 0)) +
      area (6+v) (6+w) (cusp t 1) = lossCost t v w := by
  have f : Continuous (cusp t 1) := by unfold cusp;fun_prop
  have a : 0 < 6-w := by linarith
  have b : 0 < 6-v := by linarith
  have c : 0 < 6+v := by linarith
  have d : 0 < 6+w := by linarith
  rw [lossCost,← cusp_area ht one_pos hw hw',← cusp_area ht one_pos hv hv',
    ← cusp_area ht (by norm_num : (0:ℝ)<2) hv hv',clip_area hv hv',
    ← area.adjacent a c d f,← area.adjacent a b c f]
  ring

end
end ABC3.Twelve

namespace ABC3.Twelve
open Real
noncomputable section

def missing (t : ℝ) (d : Strip) : ℝ → ℝ :=
  if d.k=2 then cusp t 1
  else if d.k=3 then fun z => cusp t 2 z - (if t=1 then clipped z else 0)
  else fun _ => 0

theorem lost (t : ℝ) {d : Strip} (ha : 0 < d.lower) (hb : 0 < d.upper) :
    area d.lower d.upper (missing t d) = mainLoss t d := by
  by_cases a : d.k=2
  · simp [missing,mainLoss,a]
  by_cases b : d.k=3
  · by_cases c : t=1
    · subst t
      norm_num [mainLoss,missing,b]
      exact area.sub ha hb (show Continuous (cusp 1 2) by unfold cusp;fun_prop) (by unfold clipped;fun_prop)
    · simp [missing,mainLoss,b,c]
  · simp [missing,mainLoss,a,b,area]

theorem cont_missing (t : ℝ) (d : Strip) : Continuous (missing t d) := by
  by_cases a : d.k=2
  · rw [missing,ite_eq_left a];unfold cusp;fun_prop
  by_cases b : d.k=3
  · rw [missing,ite_eq_right a,ite_eq_left b]
    by_cases c : t=1 <;> simp only [c,ite_true,ite_false] <;> unfold cusp <;> first | fun_prop | (unfold clipped;fun_prop)
  · rw [missing,ite_eq_right a,ite_eq_right b];exact continuous_const

namespace Profile
def V (P : Profile) := (P.v:ℝ)/200
def W (P : Profile) := (P.w:ℝ)/200
theorem sizes_real (P : Profile) : 0<P.V ∧ P.V<6 ∧ 0<P.W ∧ P.W<6 := by
  cases P <;> norm_num [V,W,v,w]
theorem no_extra (P : Profile) (j : ℕ) (t : ℝ) :
    ((P.extras j).map (mainLoss t)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  simp [mainLoss]

theorem loss_sum (P : Profile) {t : ℝ} (ht : 0 < t) :
    (P.all.map (mainLoss t)).sum = lossCost t P.V P.W := by
  obtain ⟨va,vb,wa,wb⟩ := P.sizes_real
  rw [← loss_three wa wb va vb ht]
  simp only [all,List.flatMap_cons,List.flatMap_nil,bands,List.map_append,List.sum_append,
    no_extra,List.map_nil,List.sum_nil,add_zero]
  cases P <;> norm_num [primary,mainLoss,v,w,Strip.lower,Strip.upper,V,W] <;> ring

def window (a : ℝ) : ℝ := 1/(6-a) - 1/(6+a)
def singleMass (P : Profile) := window P.W - window P.V
def tripleMass (P : Profile) := window P.V

def inactive (P : Profile) (h : ℝ) :=
  P.singleMass * min 0 (h-1) + P.tripleMass * min 0 (h-2)

def silent (h : ℝ) (d : Strip) : ℝ :=
  if d.k=2 then min 0 (h-1)
  else if d.k=3 then min 0 (h-2) else 0

def noWeight (h : ℝ) (d : Strip) := (200/(d.l:ℝ)-200/(d.h:ℝ)) * silent h d

theorem silent_extra (P : Profile) (j : ℕ) (h : ℝ) :
    ((P.extras j).map (noWeight h)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  simp [noWeight,silent]

theorem silent_sum (P : Profile) (h : ℝ) :
    (P.all.map (noWeight h)).sum = P.inactive h := by
  simp only [all,List.flatMap_cons,List.flatMap_nil,bands,List.map_append,List.sum_append,
    silent_extra,List.map_nil,List.sum_nil,add_zero]
  cases P <;> norm_num [primary,noWeight,silent,inactive,window,tripleMass,singleMass,V,W,v,w] <;> ring

theorem silent_nonneg (P : Profile) : 0 ≤ P.singleMass ∧ 0 ≤ P.tripleMass := by
  cases P <;> norm_num [window,tripleMass,singleMass,V,W,v,w]

theorem silent_monotone (P : Profile) : Monotone P.inactive := by
  intro r s rs
  have a := P.silent_nonneg.1
  have b := P.silent_nonneg.2
  unfold inactive
  gcongr

end Profile
end
end ABC3.Twelve

namespace ABC3.Twelve
open ABC3.Directed Real

/-- All ordinary-prime breakpoints are rational, even for an odd
multiplicity in the dihedral case. q is twice the depth. -/
def width (s l h : ℕ) := sub (rat s l) (rat s h)

theorem width_ok {l h s : ℕ} (hl : 0 < l) (hh : 0 < h) :
    (width s l h).has ((s:ℝ)/l - (s:ℝ)/h) :=
  (has_rat s hl).sub (has_rat s hh)

def cuspBox (q u w : ℕ) :=
  let a := min (w*q) (2400*u)
  let c := 1200*q
  let l := c-a
  let h := c+a
  let first := width (200*q) l c
  let last := width (200*q) c h
  add (mulRat (sub (logQ c l) (logQ h c)) q 12)
    (add (times (add first last) u) (mulRat (sub last first) q 2))

private theorem lines {l h c s : ℕ} (hs : 0 < s) (q u : ℕ) :
    line (l/(s:ℝ)) (c/s) ((q:ℝ)/2/6) (u-(q:ℝ)/2) +
    line (c/(s:ℝ)) (h/s) (-((q:ℝ)/2)/6) (u+(q:ℝ)/2) =
      (q:ℝ)*(log ((c:ℝ)/l)-log ((h:ℝ)/c))/12 +
      (u * ((s/(l:ℝ)-s/(c:ℝ))+(s/(c:ℝ)-s/(h:ℝ))) +
        q * ((s/(c:ℝ)-s/(h:ℝ))-(s/(l:ℝ)-s/(c:ℝ)))/2) := by
  unfold line
  simp only [div_div_div_cancel_right₀ (by positivity : (s:ℝ) ≠ 0),one_div,inv_div]
  ring

theorem cusp_check {q w : ℕ} (u : ℕ) (hq : 0 < q) (hw : w < 1200) :
    (cuspBox q u w).has (cuspSum ((q:ℝ)/2) u ((w:ℝ)/200)) := by
  let a := min (w*q) (2400*u)
  let c := 1200*q
  have ac : a < c := lt_of_le_of_lt (min_le_left _ _) (Nat.mul_lt_mul_of_pos_right hw hq)
  have hc : 0 < c := by omega
  have hl : 0 < c-a := by omega
  have hh : 0 < c+a := by omega
  have he : min ((w:ℝ)/200) (6*(u:ℝ)/((q:ℝ)/2)) = (a:ℝ)/(200*q:ℕ) := by
    unfold a
    rw [Nat.cast_min,← min_div_div_right (by positivity : (0:ℝ) ≤ (↑(200*q:ℕ):ℝ))]
    congr 1 <;> push_cast <;> field_simp
    ring
  have cent : (c:ℝ)/(200*q:ℕ)=6 := by
    unfold c;push_cast;field_simp;ring
  have cm : ((c-a:ℕ):ℝ)/(200*q:ℕ)=6 - (a:ℝ)/(200*q:ℕ) := by
    rw [Nat.cast_sub ac.le,sub_div,cent]
  have cp : ((c+a:ℕ):ℝ)/(200*q:ℕ)=6 + (a:ℝ)/(200*q:ℕ) := by
    rw [Nat.cast_add,add_div,cent]
  have split := lines (l:=c-a) (c:=c) (h:=c+a) (s:=200*q) (by positivity) q u
  rw [cm,cp,cent] at split
  have f := width_ok (s:=200*q) hl hc
  have g := width_ok (s:=200*q) hc hh
  have h := (has_logQ hc hl).sub (has_logQ hh hc)
  have cert := (h.mulRat q (by decide : 0 < 12)).add
    (((f.add g).times u).add ((g.sub f).mulRat q (by decide : 0 < 2)))
  simp only [Nat.cast_ofNat] at cert
  unfold cuspSum
  dsimp only
  rw [he,split]
  exact cert

def clipBox (v : ℕ) := sub (width 200 (1200-v) 1200) (divide (logQ 1200 (1200-v)) 6)
theorem clip_check {v : ℕ} (h : v < 1200) :
    (clipBox v).has (clipSum (v/200)) := by
  have hv : 0 < 1200-v := by omega
  have hr := (width_ok (s:=200) hv (show 0 < 1200 by decide)).sub
    ((has_logQ (by decide : 0 < 1200) hv).divide (show 0 < 6 by decide))
  have E : 6 - v/(200:ℝ) = ((1200-v:ℕ):ℝ)/200 := by
    rw [Nat.cast_sub h.le]
    push_cast;ring
  rw [clipSum,line,E]
  simp only [Nat.cast_ofNat] at hr
  unfold clipBox
  convert hr using 1
  rw [div_div_eq_mul_div,show (6:ℝ) * 200 = 1200 by norm_num,one_div,inv_div]
  ring

namespace Profile
def lossBox (P : Profile) (q : ℕ) : I :=
  sub (add (sub (cuspBox q 1 P.w) (cuspBox q 1 P.v)) (cuspBox q 2 P.v))
    (if q=2 then clipBox P.v else zero)

theorem loss_check (P : Profile) {q : ℕ} (hq : 0 < q) :
    (P.lossBox q).has (lossCost (q/2) P.V P.W) := by
  have hw : P.w < 1200 := by cases P <;> decide
  have hv : P.v < 1200 := by cases P <;> decide
  have hc : (if q=2 then clipBox P.v else zero).has
      (if (q:ℝ)/2=1 then clipSum P.V else 0) := by
    by_cases h : q=2
    · subst q;norm_num;exact clip_check hv
    · have h' : (q:ℝ)/2 ≠ 1 := by
        intro h1
        have : (q:ℝ)=2 := by linarith
        exact h (by exact_mod_cast this)
      rw [ite_eq_right h,ite_eq_right h'];exact has_zero
  have g := (((cusp_check 1 hq hw).sub (cusp_check 1 hq hv)).add (cusp_check 2 hq hv)).sub hc
  simpa only [Nat.cast_one,Nat.cast_ofNat,lossBox,lossCost,V,W] using g
end Profile
end ABC3.Twelve

namespace ABC3.Twelve
open Real ABC3.Directed

theorem loss_antitone {s t : ℝ} (hs : 1 < s) (ht : s ≤ t)
    (P : Profile) : lossCost t P.V P.W ≤ lossCost s P.V P.W := by
  rw [← P.loss_sum (by linarith : 0<t),← P.loss_sum (by linarith : 0<s)]
  apply List.sum_le_sum
  intro d hd
  have dl : 0 < d.lower := by
    have := (P.band_info d hd).1
    unfold Strip.lower
    positivity
  have du : d.lower ≤ d.upper := by
    unfold Strip.lower Strip.upper
    gcongr
    exact (P.band_info d hd).2.1.le
  have le (u : ℝ) : area d.lower d.upper (cusp t u) ≤ area d.lower d.upper (cusp s u) := by
    refine area.mono dl du (by unfold cusp;fun_prop) (by unfold cusp;fun_prop) ?_
    intro z _ _
    unfold cusp
    exact max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) _)
  unfold mainLoss
  simp only [ite_eq_right (show t ≠ 1 by linarith),ite_eq_right hs.ne',sub_zero]
  split_ifs <;> first | exact le _ | exact le_rfl

/-- act and pole indicate which of a,b,c is measured. Dihedral depths are
half the multiplicity and their pole order doubles. -/
inductive Leg
  | act
  | pole
  | doubleAct
  | doublePole
  deriving DecidableEq,Repr,Inhabited

def Leg.active : Leg → Bool | .act | .doubleAct => true | _ => false
def Leg.q (l : Leg) (m : ℕ) := if l = .doubleAct then m else 2*m
def Leg.h (l : Leg) (m : ℕ) := if l = .doublePole then 2*m else m

noncomputable def Leg.rate (l : Leg) (P : Profile) (m : ℕ) :=
  if l.active then -lossCost (((l.q m):ℝ)/2) P.V P.W
  else P.inactive ((l.h m:ℝ)/12)

theorem Leg.q_pos (l : Leg) {m : ℕ} (hm : 0 < m) : 0 < l.q m := by
  unfold q; split <;> omega

theorem Leg.monotone (l : Leg) (P : Profile) {m : ℕ} (hm : 120 ≤ m) :
    l.rate P 120 ≤ l.rate P m := by
  have base : 1 < (l.q 120:ℝ)/2 := by cases l <;> norm_num [q]
  have a : l.q 120 ≤ l.q m := by unfold q;split <;> omega
  have b : l.h 120 ≤ l.h m := by unfold h;split <;> omega
  unfold rate
  split
  · exact neg_le_neg (loss_antitone base (by gcongr) P)
  · apply P.silent_monotone; gcongr

def windowBox (d : ℕ) := width 200 (1200-d) (1200+d)

theorem window_check {w : ℕ} (hw : w < 1200) :
    (windowBox w).has (Profile.window ((w:ℝ)/200)) := by
  have h := width_ok (s:=200) (by omega : 0 < 1200-w) (by omega : 0 < 1200+w)
  unfold Profile.window
  have l : 6 - (w:ℝ)/200 = (↑(1200-w:ℕ):ℝ)/200 := by
    rw [Nat.cast_sub hw.le]
    push_cast; ring
  have r : 6 + (w:ℝ)/200 = (↑(1200+w:ℕ):ℝ)/200 := by push_cast;ring
  rw [l,r,one_div,one_div, inv_div,inv_div]
  simp only [Nat.cast_ofNat] at h
  exact h

def negPartBox (u : I) (m k : ℕ) := neg (mulRat u (12*k-m) 12)

theorem negPart_check {u : I} {x : ℝ} (h : u.has x) (m k : ℕ) :
    (negPartBox u m k).has (x*min 0 ((m:ℝ)/12-k)) := by
  have v := (h.mulRat (12*k-m) (show 0 < 12 by decide)).neg
  unfold negPartBox
  convert v using 1
  rcases le_total (12*k) m with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,min_eq_left (by
      have h1 : 12*(k:ℝ) ≤ m := by exact_mod_cast h
      linarith : 0 ≤ (m:ℝ)/12-k)]
    ring
  · have h1 : (m:ℝ) ≤ 12*(k:ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h,min_eq_right (by linarith : (m:ℝ)/12-k ≤ 0)]
    push_cast
    ring

def Profile.poleBox (P : Profile) (m : ℕ) :=
  add (negPartBox (sub (windowBox P.w) (windowBox P.v)) m 1)
    (negPartBox (windowBox P.v) m 2)

theorem Profile.pole_check (P : Profile) (m : ℕ) :
    (P.poleBox m).has (P.inactive ((m:ℝ)/12)) := by
  have w := window_check (by cases P <;> decide : P.w < 1200)
  have v := window_check (by cases P <;> decide : P.v < 1200)
  have h := (negPart_check (w.sub v) m 1).add (negPart_check v m 2)
  simp only [Nat.cast_one,Nat.cast_ofNat] at h
  exact h

def Leg.rateBox (l : Leg) (P : Profile) (m : ℕ) :=
  if l.active then neg (P.lossBox (l.q m)) else P.poleBox (l.h m)

theorem Leg.rate_check (l : Leg) (P : Profile) {m : ℕ} (hm : 0 < m) :
    (l.rateBox P m).has (l.rate P m) := by
  unfold rateBox rate
  split
  · exact (P.loss_check (l.q_pos hm)).neg
  · exact P.pole_check _

def Leg.check (l : Leg) (P : Profile) (col : Column) :=
  (List.range 120).all fun i =>
    decide ((col.vo[i]?.getD 0)*10^10 ≤ (l.rateBox P (i+1)).lo)

theorem Leg.get_ordinary {l : Leg} {P : Profile} {col : Column} (h : l.check P col) (five : col.v5=col.vo)
    {p m : ℕ} (hp : 5 ≤ p) (hm : 0 < m) :
    (col.get p m : ℝ) ≤ 1000000 * l.rate P m := by
  let k := min m 120
  have kk : 0 < k := by unfold k;omega
  have h' := of_decide_eq_true (List.all_eq_true.mp h (k-1) (List.mem_range.mpr (by unfold k;omega)))
  rw [show k-1+1=k by omega] at h'
  have e : col.get p m = col.vo[k-1]?.getD 0 := by
    simp [Column.get,lookup,k,show p ≠ 2 by omega,show p ≠ 3 by omega, five]
  rw [e]
  have lo : ((col.vo[k-1]?.getD 0):ℝ)*10^10 ≤ (l.rateBox P k).lo := by exact_mod_cast h'
  have r := (l.rate_check P kk).1
  have le : l.rate P k ≤ l.rate P m := by
    rcases le_total m 120 with a|a
    · rw [show k=m from min_eq_left a]
    · rw [show k=120 from min_eq_right a]
      exact l.monotone P a
  unfold S Logarithms.scale at r
  push_cast at r
  linarith only [lo,r,le]

end ABC3.Twelve

