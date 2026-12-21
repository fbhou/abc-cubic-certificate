import ABC3.TwelveTransfer

namespace ABC3.Twelve
open Real ABC3.Directed

/-- Dyadic blocks of lower endpoints, in units 10^(-16). -/
def partialHarmonic : ℕ → ℕ → ℕ
  | 0, m => S/(m+1)
  | n+1, m => partialHarmonic n m + partialHarmonic n (m+2^n)

theorem partial_bound (n m : ℕ) :
    (partialHarmonic n m:ℝ) ≤ S*((harmonic (m+2^n):ℝ)-harmonic m) := by
  induction n generalizing m with
  | zero =>
    rw [partialHarmonic,pow_zero,harmonic_succ,Rat.cast_add,add_sub_cancel_left,
      Rat.cast_inv,Rat.cast_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self S (m+1)
  | succ n ih =>
    rw [partialHarmonic,Nat.cast_add,pow_succ,mul_two,← add_assoc]
    linarith only [ih m,ih (m+2^n)]

theorem euler_lower (n : ℕ) :
    (partialHarmonic n 0:ℝ) - (logQ (2^n+1) 1).hi ≤ S*eulerMascheroniConstant := by
  have h := partial_bound n 0
  rw [zero_add,harmonic_zero,Rat.cast_zero,sub_zero] at h
  have r := (has_logQ (show 0<2^n+1 by positivity) (show 0<1 by decide)).2
  rw [Nat.cast_one,div_one,Nat.cast_add,Nat.cast_one] at r
  have e := mul_le_mul_of_nonneg_left (eulerMascheroniSeq_lt_eulerMascheroniConstant (2^n)).le positive.le
  rw [eulerMascheroniSeq] at e
  linarith only [h,r,e]

set_option maxHeartbeats 2000000 in
private theorem euler_integer : (5772070000000000:ℤ) ≤
    (partialHarmonic 16 0:ℤ) - (logQ (2^16+1) 1).hi := by decide +kernel

theorem gamma_lower : 241508/100000 ≤ H.gamma := by
  have e : (5772070000000000:ℝ) ≤ S*eulerMascheroniConstant :=
    (show (5772070000000000:ℝ) ≤ partialHarmonic 16 0 - ((logQ (2^16+1) 1).hi:ℝ)
      by exact_mod_cast euler_integer).trans (euler_lower _)
  have a : (18378760000000000:ℤ) ≤ (logQ 6283184 1000000).lo := by decide +kernel
  have b : (18378760000000000:ℝ) ≤ S*log (2*Real.pi) := by
    have k := (has_logQ (show 0 < 6283184 by decide) (show 0 < 1000000 by decide)).1
    refine le_trans (show (18378760000000000:ℝ) ≤ _ by exact_mod_cast a) (le_trans k ?_)
    apply mul_le_mul_of_nonneg_left _ positive.le
    apply Real.log_le_log (by positivity)
    norm_num; linarith only [Real.pi_gt_d6]
  norm_num [S,Logarithms.scale] at e b
  unfold H.gamma;linarith

end ABC3.Twelve


namespace ABC3.Twelve
open Real Set MeasureTheory intervalIntegral
noncomputable section

def xlog (x : ℝ) := x*log x

theorem entropy_eq {a b : ℝ} (ha : 0<a) (hb : a<b) :
    (b-a)*H.entropy (b/a) = xlog b-xlog a-xlog (b-a) := by
  have hn := sub_pos.mpr hb
  unfold H.entropy xlog
  rw [div_sub_one ha.ne',log_div (ha.trans hb).ne' ha.ne',log_div hn.ne' ha.ne']
  field_simp
  ring

theorem shift_sub_log (a b z : ℝ) :
    IntervalIntegrable (fun x => log (z-x)) MeasureTheory.volume a b := by
  simpa only [sub_sub_cancel] using
    (intervalIntegrable_log' (a:=z-a) (b:=z-b)).comp_sub_left z

theorem shift_add_log (a b z : ℝ) :
    IntervalIntegrable (fun x => log (x+z)) MeasureTheory.volume a b := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegrable_log' (a:=a+z) (b:=b+z)).comp_add_right z

theorem inverse_area {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ u in a..b, u⁻¹) = log b-log a := by
  rw [integral_inv,log_div hb.ne' ha.ne']
  intro h
  exact ((lt_min ha hb).trans_le h.1).false

/-- Touching rectangles are included. The inner integral at one
shared endpoint has no effect on the outer integral. -/
theorem parallel_eq {a b c d : ℝ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    H.parallel a b c d = xlog (d-a)-xlog (d-b)-xlog (c-a)+xlog (c-b) := by
  have g : H.parallel a b c d = ∫ x in a..b, log (d-x)-log (c-x) := by
    apply integral_congr_uIoo
    rw [uIoo_of_le hab]
    intro x hx
    have lt := hx.2.trans_le hbc
    exact (integral_comp_sub_right (fun y : ℝ => y⁻¹) x).trans
      (inverse_area (sub_pos.mpr lt) (sub_pos.mpr (lt.trans_le hcd)))
  rw [g,integral_sub (shift_sub_log _ _ _) (shift_sub_log _ _ _),
    integral_comp_sub_left log,integral_comp_sub_left log,integral_log,integral_log]
  unfold xlog;ring

theorem reflected_eq {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c) (hcd : c≤d) :
    H.reflected a b c d = xlog (b+d)-xlog (b+c)-xlog (a+d)+xlog (a+c) := by
  have g : H.reflected a b c d = ∫ x in a..b, log (x+d)-log (x+c) := by
    apply integral_congr_uIoo
    rw [uIoo_of_le hab]
    intro x hx
    have lt := ha.trans hx.1
    exact (integral_comp_add_left (fun y : ℝ => y⁻¹) x).trans
      (inverse_area (add_pos lt hc) (add_pos lt (hc.trans_le hcd)))
  rw [g,integral_sub (shift_add_log _ _ _) (shift_add_log _ _ _),
    integral_comp_add_right log,integral_comp_add_right log,integral_log,integral_log]
  unfold xlog;ring

end
end ABC3.Twelve

namespace ABC3.Twelve.Energy
open ABC3.Directed
def single (a b : ℕ) := if a=0 then zero else mulRat (fastLog a b) a b
def plus (a b : ℕ) := single (200*(a+b)) (a*b)
def minus (a b : ℕ) := single (200*(b-a)) (a*b)

def surface (a b : Strip) :=
  add (sub (sub (plus a.l b.l) (plus a.l b.h)) (plus a.h b.l)) (plus a.h b.h)
def cross (a b : Strip) :=
  add (sub (sub (minus a.l b.h) (minus a.l b.l)) (minus a.h b.h)) (minus a.h b.l)

theorem single_has (a : ℕ) {b : ℕ} (hb : 0<b) :
    (single a b).has (xlog (a/b)) := by
  unfold single
  split
  next e => rw [e,Nat.cast_zero,zero_div,xlog,zero_mul];exact has_zero
  next e =>
    have h := (has_fast (Nat.pos_of_ne_zero e) hb).mulRat a hb
    rw [xlog,div_mul_eq_mul_div]
    exact h

theorem single200 {a : ℕ} (ha : 0<a) : (single 200 a).has (xlog (200/a)) := by
  simpa only [Nat.cast_ofNat] using single_has 200 ha

theorem plus_has {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (plus a b).has (xlog (200/a+200/b)) := by
  rw [show (200:ℝ)/a+200/b=(↑(200*(a+b):ℕ):ℝ)/↑(a*b:ℕ) by push_cast;field_simp;ring]
  exact single_has _ (Nat.mul_pos ha hb)

theorem minus_has {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    (minus a b).has (xlog (200/a-200/b)) := by
  have hb := ha.trans_le hab
  rw [show (200:ℝ)/a-200/b=(↑(200*(b-a):ℕ):ℝ)/↑(a*b:ℕ) by
    rw [Nat.cast_mul,Nat.cast_sub hab];push_cast;field_simp]
  exact single_has _ (Nat.mul_pos ha hb)

theorem lo_pos {a : Strip} (h : 0<a.l) (w : a.l<a.h) :
    0<a.lo ∧ a.lo<a.hi := by
  have hh := h.trans w
  unfold Strip.lo Strip.hi
  exact ⟨by positivity,div_lt_div_of_pos_left (by norm_num) (by positivity) (by exact_mod_cast w)⟩

theorem surface_has {a b : Strip} (ha : 0<a.l) (wa : a.l<a.h)
    (hb : 0<b.l) (wb : b.l<b.h) :
    (surface a b).has (H.reflected b.lo b.hi a.lo a.hi) := by
  obtain ⟨u,l⟩ := lo_pos ha wa
  obtain ⟨v,r⟩ := lo_pos hb wb
  rw [reflected_eq v r.le u l.le,add_comm b.hi a.hi,add_comm b.lo a.hi,
    add_comm b.hi a.lo,add_comm b.lo a.lo,
    show xlog (a.hi+b.hi)-xlog (a.lo+b.hi)-xlog (a.hi+b.lo)+xlog (a.lo+b.lo) =
       xlog (a.hi+b.hi)-xlog (a.hi+b.lo)-xlog (a.lo+b.hi)+xlog (a.lo+b.lo) by ring]
  exact (((plus_has ha hb).sub (plus_has ha (hb.trans wb))).sub
    (plus_has (ha.trans wa) hb)).add (plus_has (ha.trans wa) (hb.trans wb))

theorem cross_has {a b : Strip} (ha : 0<a.l) (wa : a.l<a.h)
    (hb : 0<b.l) (wb : b.l<b.h) (u : a.h≤b.l) :
    (cross a b).has (H.parallel b.lo b.hi a.lo a.hi) := by
  have v : b.hi ≤ a.lo := by
    unfold Strip.hi Strip.lo
    apply div_le_div_of_nonneg_left (by norm_num) _ (by exact_mod_cast u)
    have := ha.trans wa
    positivity
  rw [parallel_eq (lo_pos hb wb).2.le v (lo_pos ha wa).2.le]
  exact (((minus_has ha (by omega : a.l≤b.h)).sub (minus_has ha (by omega : a.l≤b.l))).sub
    (minus_has (ha.trans wa) (by omega : a.h≤b.h))).add (minus_has (ha.trans wa) u)

end ABC3.Twelve.Energy

namespace ABC3.Twelve.Energy
open ABC3.Directed

def main (a : Strip) :=
  sub (sub (sub (single 200 a.l) (single 200 a.h)) (minus a.l a.h))
    (mulRat (sub (rat 200 a.l) (rat 200 a.h)) 241508 100000)
def signed (b : Bool) (u : I) := if b then neg u else u
def diag (r : Bool) (a : Strip) :=
  mulRat (add (main a) (divide (signed r (surface a a)) 2)) (a.k^2) 4
def pair (r : Bool) (a b : Strip) :=
  mulRat (add (signed (a.i=b.i) (cross a b))
    (signed (r && a.i=b.i) (surface a b))) (a.k*b.k) 4
def energyBox (r : Bool) : List Strip → I
  | [] => zero
  | a::as => add (add (diag r a) (total as (pair r a))) (energyBox r as)
def price (P : Profile) (r : Bool) := total names (fun j => energyBox r (P.bands j))

theorem signed_has {u : I} {x : ℝ} (h : u.has x) (b : Bool) :
    (signed b u).has ((if b then (-1:ℝ) else 1)*x) := by
  cases b
  · simpa [signed] using h
  · simpa [signed] using h.neg

theorem pair_has {a b : Strip} (ha : 0<a.l) (wa : a.l<a.h)
    (hb : 0<b.l) (wb : b.l<b.h) (u : a.h≤b.l) (r : Bool) :
    (pair r a b).has (H.pair r a b) := by
  have h := ((signed_has (cross_has ha wa hb wb u) (a.i=b.i)).add
    (signed_has (surface_has ha wa hb wb) (r && a.i=b.i))).mulRat (a.k*b.k) (show 0<4 by decide)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [H.pair,H.sign,H.reflection,div_mul_eq_mul_div]
  exact h

theorem main_has {a : Strip} (ha : 0<a.l) (wa : a.l<a.h) :
    (main a).has ((a.hi-a.lo)*(H.entropy (a.hi/a.lo)-241508/100000)) := by
  have hh := ha.trans wa
  have h := ((has_rat 200 ha).sub (has_rat 200 hh)).mulRat 241508 (show 0<100000 by decide)
  simp only [Nat.cast_ofNat] at h
  obtain ⟨u,v⟩ := lo_pos ha wa
  rw [mul_sub,entropy_eq u v,show (a.hi-a.lo)*(241508/100000)=241508*(a.hi-a.lo)/100000 by ring]
  exact (((single200 ha).sub (single200 hh)).sub (minus_has ha wa.le)).sub h

theorem diag_hi {a : Strip} (ha : 0<a.l) (wa : a.l<a.h) (r : Bool) :
    S*H.diagonal r a ≤ (diag r a).hi := by
  have h := ((main_has ha wa).add ((signed_has (surface_has ha wa ha wa) r).divide
    (show 0<2 by decide))).mulRat (a.k^2) (show 0<4 by decide)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ positive.le) h.2
  rw [H.diagonal,H.reflection,div_mul_eq_mul_div]
  simp only [eq_self,and_true]
  have g := mul_le_mul_of_nonneg_left (show (241508:ℝ)/100000 ≤ H.gamma from gamma_lower) (sub_nonneg.mpr (lo_pos ha wa).2.le)
  have f := mul_le_mul_of_nonneg_left g (sq_nonneg (a.k:ℝ))
  linarith only [f]

theorem calc_hi (L : List Strip) (r : Bool) (ok : ∀ a ∈ L, 0<a.l ∧ a.l<a.h)
    (sort : L.Pairwise (fun a b => a.h≤b.l)) :
    S*H.energy r L ≤ (energyBox r L).hi := by
  induction L with
  | nil => simp [H.energy,energyBox,zero]
  | cons a l ih =>
    have ah := ok a List.mem_cons_self
    have lh : ∀ b∈l, 0<b.l ∧ b.l<b.h := fun b h => ok b (List.mem_cons_of_mem _ h)
    obtain ⟨sep,sorted⟩ := List.pairwise_cons.mp sort
    have hh := has_total l (f:=pair r a) (g:=H.pair r a) (fun b h =>
      pair_has ah.1 ah.2 (lh _ h).1 (lh _ h).2 (sep b h) r)
    rw [energyBox,H.energy,mul_add,mul_add]
    simp only [add,Int.cast_add]
    exact add_le_add (add_le_add (diag_hi ah.1 ah.2 r) hh.2) (ih lh sorted)

theorem price_hi (P : Profile) (r : Bool) :
    S*H.infinity P.bands r ≤ (price P r).hi := by
  rw [H.infinity,← List.sum_map_mul_left,price,total]
  rw [Int.cast_list_sum,List.map_map]
  apply List.sum_le_sum
  intro j hj
  obtain ⟨a,b⟩ := P.good j hj
  exact calc_hi _ r (fun d hd => by have := b d hd;omega) a

end ABC3.Twelve.Energy

namespace ABC3.Twelve.Energy
open ABC3.Directed
def cap (P : Profile) (r : Bool) : ℤ :=
  match P with
  | .first => -5632076000000000
  | .second => if r then -12795911000000000 else -7569491000000000

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem upper (τ : Test) :
    S*H.infinity τ.shape.bands τ.realCircle ≤ (cap τ.shape τ.realCircle:ℝ) := by
  apply (price_hi _ _).trans
  apply Int.cast_le.mpr
  cases τ <;> decide +kernel
end ABC3.Twelve.Energy

