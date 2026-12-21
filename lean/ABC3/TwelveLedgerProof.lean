import ABC3.TwelveReward
import ABC3.TwelveDocket

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed

theorem series_eq (a b k i x : ℕ) : series a b k i x = oddTerms a b k i x := by
  induction k generalizing i x with
  | zero => rfl
  | succ k ih => rw [series,oddTerms,ih]
theorem part_eq (a b : ℕ) : logPart a b=quick a b := by
  rw [logPart,series_eq];rfl

theorem bitlo : (↑(logPart 1 3):ℤ) = two.lo := by decide +kernel
theorem bithi : (↑(logPart 1 3):ℤ)+100 = two.hi := by decide +kernel

theorem lower_eq (a b : ℕ) : (logNat a b false:ℤ)=(fastUp a b).lo := by
  simp only [logNat,Bool.false_eq_true,ite_false,fastUp,add,times, Nat.cast_add,
    Nat.cast_mul,← bitlo,part_eq]
theorem upper_eq (a b : ℕ) : (logNat a b true:ℤ)=(fastUp a b).hi := by
  simp only [logNat,ite_true,fastUp,add,times,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat,← bithi,part_eq]
  ring

theorem log_bounds {a b : ℕ} (hb : 0<b) (h : b≤a) :
    (logNat a b false:ℝ) ≤ S*Real.log ((a:ℝ)/b) ∧
    S*Real.log ((a:ℝ)/b) ≤ (logNat a b true:ℝ) := by
  have k := has_fast (hb.trans_le h) hb
  rw [fastLog,ite_eq_right (not_lt.mpr h),I.has,← lower_eq,← upper_eq] at k
  simpa only [Int.cast_natCast] using k

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section

def lerp (a b x y z : ℚ) : ℚ := x+(z-a)*(y-x)/(b-a)

theorem lerp_affine {a b : ℚ} (h : a<b) (u v z : ℚ) :
    lerp a b (u*a+v) (u*b+v) z=u*z+v := by
  unfold lerp;field_simp [sub_pos.mpr h];ring

theorem lerp_add (a b x y t u z : ℚ) :
    lerp a b (x+t) (y+u) z=lerp a b x y z+lerp a b t u z := by unfold lerp;ring
theorem lerp_sub (a b x y t u z : ℚ) :
    lerp a b (x-t) (y-u) z=lerp a b x y z-lerp a b t u z := by unfold lerp;ring
theorem lerp_mul (a b x y u z : ℚ) :
    lerp a b (u*x) (u*y) z=u*lerp a b x y z := by unfold lerp;ring
@[simp] theorem lerp_const (a b x z : ℚ) : lerp a b x x z=x := by simp [lerp]

theorem lerp_mono {a b x y t u z : ℚ} (ab : a<b) (l : a≤z) (r : z≤b)
    (h : x≤t) (g : y≤u) : lerp a b x y z≤lerp a b t u z := by
  have v : 0<b-a := sub_pos.mpr ab
  unfold lerp
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr g)]

def Line.atPoint (u : Line) (n : ℕ) (z : ℚ) : ℚ :=
  lerp (u.l:ℚ) (u.h:ℚ) u.a u.b (z*n)/level
def Line.areaPiece (u : Line) (n : ℕ) : H.Piece :=
  ⟨u.l/n,u.h/n, fun z =>
    ((z*n-u.l)*(u.b-u.a)/(u.h-u.l)+u.a)/level⟩

theorem Line.cast (u : Line) (n : ℕ) (z : ℚ) :
    (u.atPoint n z:ℝ)=(u.areaPiece n).f z := by
  simp only [atPoint,areaPiece,lerp]
  push_cast;ring

theorem Line.cont (u : Line) (n : ℕ) : Continuous (u.areaPiece n).f := by
  unfold areaPiece;dsimp only;fun_prop

theorem price_floor (x : ℤ) {n : ℕ} (hn : 0<n) :
    ((x/n:ℤ):ℝ) ≤ (x:ℝ)/n := by
  rw [le_div_iff₀ (by positivity)];exact floor_le _ hn

theorem logTerm (x : ℤ) {a b : ℕ} (ha : 0<a) (h : a<b) :
    ((if x=0 then 0 else x*(logNat b a (decide (x<0)):ℤ)/(↑(b-a):ℤ):ℤ):ℝ)
      ≤ x*S*log ((b:ℝ)/a)/(b-a) := by
  obtain ⟨l,u⟩ := log_bounds ha h.le
  have g := Nat.sub_pos_of_lt h
  split
  next e => simp [e]
  next =>
    apply (price_floor _ g).trans
    rw [Nat.cast_sub h.le,Int.cast_mul,Int.cast_natCast,mul_assoc (x:ℝ)]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast h.le))
    by_cases m : x<0
    · rw [decide_eq_true m]
      exact mul_le_mul_of_nonpos_left u (by exact_mod_cast m.le)
    · rw [decide_eq_false m]
      exact mul_le_mul_of_nonneg_left l (by exact_mod_cast le_of_not_gt m)

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section

theorem precision_eq : precision=S := by decide
theorem lpos : 0 < level := by decide

namespace Line
variable {u : Line} {d : ℕ}

theorem value (hd : 0<d) (hl : 0<u.l) (hr : u.l<u.h) :
    (u.areaPiece d).value =
      (d:ℝ)/level * (((u.b:ℝ)-u.a)*log ((u.h:ℝ)/u.l)/(u.h-u.l)+
        u.a/u.l+ -(u.b:ℝ)/u.h) := by
  have h := hl.trans hr
  have g : (0:ℝ)<u.h-u.l := sub_pos.mpr (by exact_mod_cast hr)
  have t := lpos
  let A := ((u.b:ℝ)-u.a)*d/(u.h-u.l)/level
  let B := ((u.a:ℝ)*u.h-u.b*u.l)/(u.h-u.l)/level
  have e : (u.areaPiece d).f=fun z => A*z+B := by
    funext z
    unfold areaPiece A B
    dsimp only
    field_simp;ring
  rw [H.Piece.value,e]
  simp only [areaPiece,Rat.cast_div,Rat.cast_natCast]
  rw [area.affine (by positivity) (by positivity),line,
    div_div_div_cancel_right₀ (by positivity : (d:ℝ) ≠ 0)]
  unfold A B
  field_simp;ring

theorem lower (hd : 0<d) (hl : 0<u.l) (hr : u.l<u.h) :
    (u.pay d:ℝ) ≤ S*(u.areaPiece d).value := by
  have h := hl.trans hr
  have a := logTerm (u.b-u.a) hl hr
  have b := price_floor ((precision:ℤ)*u.a) hl
  have c := price_floor ((precision:ℤ)* -u.b) h
  rw [value hd hl hr]
  unfold pay
  dsimp only
  apply (price_floor _ lpos).trans
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_add]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add a b) c) (Nat.cast_nonneg d)) (Nat.cast_nonneg level))
  rw [precision_eq]
  push_cast
  exact le_of_eq (by ring)

theorem valid {b : Strip} (hd : 0<d) (hl : b.start ≤ (u.l:ℚ)/d)
    (hr : (u.h:ℚ)/d ≤ b.stop) (hw : u.l<u.h) : (u.areaPiece d).valid b :=
  ⟨hl,div_le_div_of_nonneg_right (Nat.cast_le.mpr hw.le) (by positivity),hr,u.cont d⟩

theorem lie {z : ℚ} (hd : 0<d) :
    ((u.areaPiece d).l ≤ z ∧ z < (u.areaPiece d).h) ↔
      (u.l:ℚ) ≤ z*d ∧ z*d < u.h :=
  and_congr (div_le_iff₀ (by positivity)) (lt_div_iff₀ (by positivity))

end Line
end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed NumberField Period

def Band.toStrip (a : Band) : Strip := ⟨a.j,a.i,a.k,a.l,a.h⟩
def second (B : Profile) : Bool := match B with | .first => false | .second => true

set_option maxRecDepth 8192 in
theorem ordinary_bands (B : Profile) :
    (program (second B)).map Band.toStrip=B.all := by cases B <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unique (B : Profile) : B.all.Nodup := by cases B <;> decide +kernel

noncomputable section
def receipts (g : List H.Piece) := (g.map H.Piece.value).sum
def active (g : List H.Piece) (z : ℚ) := (g.map (fun r => r.atRat z)).sum

def AtBand (B : Profile) (p : ℕ) (g : Region) (q : ℚ) (d : Strip)
    (Z : List H.Piece) : Prop :=
  (∀ a∈Z, a.valid d) ∧
  ∀ sign : Bool, ∀ z : ℚ, d.inside z →
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : Triple} {τ : Test}
    (e : Cover E t τ) {v : FinitePlace E} (W : Completion e.fields p v)
    {R K : Type} [CommRing R] [Field K] {P : Slot R K}
    (O : W.Orbit (e.localPi p) (d.label sign) P) (b : Bool) (x : E),
    g.holds W.V e.F.toSubfield x 1 →
    ∀ r, alignedRead O B g.toward b x z (z*q/6) d r →
      active Z z ≤ (d.k:ℝ)*scaleOrder g d + amount d.k r

variable {B : Profile} {p : ℕ} {g : Region} {q : ℚ} {d : Strip}

theorem gather {α : Type} (L : List α) (key : α → Strip)
    (draw : α → List H.Piece) (price : α → ℝ)
    (keyed : L.map key=B.all)
    (each : ∀ a∈L, AtBand B p g q (key a) (draw a) ∧ price a ≤ S*receipts (draw a))
    {A : ℝ} (total : S*A ≤ (L.map price).sum) : Enough B p g q A := by
  classical
  have un : (L.map key).Nodup := by rw [keyed];exact unique _
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map key un)).mp un
  let present (d : Strip) := ∃ a∈L, key a=d
  let bill (d : Strip) := if h : present d then draw h.choose else []
  have val (a : α) (h : a∈L) : bill (key a)=draw a := by
    have z : present (key a) := ⟨a,h,rfl⟩
    rw [show bill (key a)=draw z.choose from dite_eq_left z,
      inj z.choose z.choose_spec.1 a h z.choose_spec.2]
  have ok (d : Strip) (hd : d∈B.all) : AtBand B p g q d (bill d) := by
    rw [← keyed] at hd
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hd
    rw [val a h];exact (each a h).1
  refine ⟨bill,fun a h => (ok a h).1,fun a h => (ok a h).2,?_⟩
  apply le_of_mul_le_mul_left _ ABC3.Directed.positive
  refine total.trans ?_
  rw [H.integral,Profile.pieces,← keyed,List.map_map,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a ha
  dsimp only [Function.comp_apply]
  rw [val a ha]
  exact (each a ha).2

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed
noncomputable section

structure Tile where
  item : H.Piece
  score : ℤ

def Tile.sound (t : Tile) := Continuous t.item.f ∧ t.item.l<t.item.h ∧
    (t.score:ℝ) ≤ S*t.item.value

def filled (R : Tile → Prop) (u v : ℚ) : List Tile → Prop
  | [] => u=v
  | a::as => a.item.l=u ∧ a.sound ∧ R a ∧ filled R a.item.h v as

variable {R : Tile → Prop} {u v : ℚ} {L : List Tile} {z : ℚ}

theorem filled.le (h : filled R u v L) : u≤v := by
  induction L generalizing u with
  | nil => exact (show u=v from h).le
  | cons a L ih =>
    obtain ⟨rfl,g,_,l⟩ := h
    exact g.2.1.le.trans (ih l)

theorem filled.valid (h : filled R u v L) {d : Strip} (a : d.start≤u) (b : v≤d.stop) :
    ∀ x ∈ L.map Tile.item, x.valid d := by
  induction L generalizing u with
  | nil => simp
  | cons m L ih =>
    obtain ⟨rfl,g,_,l⟩ := h
    intro x hx
    rw [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl|f
    · exact ⟨a,g.2.1.le,l.le.trans b,g.1⟩
    · exact ih l (a.trans g.2.1.le) _ f

theorem filled.cash (h : filled R u v L) :
    ((L.map Tile.score).sum:ℝ) ≤ S*receipts (L.map Tile.item) := by
  induction L generalizing u with
  | nil => simp [receipts]
  | cons a L ih =>
    obtain ⟨_,g,_,l⟩ := h
    simp only [List.map_cons,List.sum_cons,receipts,Int.cast_add,mul_add]
    exact add_le_add g.2.2 (ih l)

theorem filled.miss (h : filled R u v L) (hz : z<u) :
    active (L.map Tile.item) z=0 := by
  induction L generalizing u with
  | nil => simp [active]
  | cons a L ih =>
    obtain ⟨rfl,g,_,l⟩ := h
    rw [List.map_cons]
    change a.item.atRat z + active (L.map Tile.item) z=0
    rw [ih l (hz.trans g.2.1)]
    simp [H.Piece.atRat,hz.not_ge]

theorem filled.chosen (h : filled R u v L) (hu : u≤z) (hv : z<v) :
    ∃ a : Tile, R a ∧ a.item.l ≤ z ∧ z<a.item.h ∧
      active (L.map Tile.item) z=a.item.f z := by
  induction L generalizing u with
  | nil => rw [filled] at h;linarith
  | cons a L ih =>
    obtain ⟨rfl,g,r,l⟩ := h
    by_cases b : z<a.item.h
    · refine ⟨a,r,hu,b,?_⟩
      rw [List.map_cons]
      change a.item.atRat z + active (L.map Tile.item) z=_
      rw [l.miss b];simp [H.Piece.atRat,hu,b]
    · obtain ⟨w,vv,p,q,e⟩ := ih l (le_of_not_gt b)
      refine ⟨w,vv,p,q,?_⟩
      rw [List.map_cons]
      change a.item.atRat z + active (L.map Tile.item) z=_
      rw [e];simp [H.Piece.atRat,b]

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed NumberField Period
noncomputable section

def Admits (B : Profile) (p : ℕ) (g : Region) (q : ℚ)
    (d : Strip) (z u : ℚ) : Prop :=
  ∀ sign : Bool, ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {t : Triple} {τ : Test} (e : Cover E t τ) {v : FinitePlace E}
    (W : Completion e.fields p v)
    {R K : Type} [CommRing R] [Field K] {P : Slot R K}
    (O : W.Orbit (e.localPi p) (d.label sign) P) (b : Bool) (x : E),
    g.holds W.V e.F.toSubfield x 1 →
    ∀ r, alignedRead O B g.toward b x z (z*q/6) d r →
      u ≤ (d.k:ℚ)*scaleOrder g d + amount d.k r

def slab (l h : ℕ) (u : ℤ) : Tile :=
  ⟨⟨l/200,h/200,fun _ => (u:ℝ)/60⟩,flatAmount u l h⟩

theorem slab_sound {l h : ℕ} (u : ℤ) (hl : 0<l) (hu : l<h) : (slab l h u).sound := by
  refine ⟨continuous_const,div_lt_div_of_pos_right (Nat.cast_lt.mpr hu) (by norm_num),?_⟩
  have hh := hl.trans hu
  simp only [slab,H.Piece.value,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [area.const (by positivity) (by positivity),flatAmount,precision_eq]
  have v := price_floor ((S:ℤ)*u*200*((h:ℤ)-l)) (show 0<60*l*h by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at v
  apply v.trans
  push_cast
  exact le_of_eq (by field_simp)

def puzzle (f : Fixed) (b : Band) : ℕ → List Segment → List Tile
  | _,[] => []
  | l,s::ss => slab l s.h (estimate f b s.how)::puzzle f b s.h ss

def GoodSlab (u : Bool) (f : Fixed) (b : Band) (r : Tile) : Prop :=
  ∃ l h : ℕ, ∃ m, ready u f b l h m ∧ r=slab l h (estimate f b m)

theorem puzzle_valid {f : Fixed} {b : Band} {u : Bool}
    {l : ℕ} {ss : List Segment} (hl : 0<l) (h : fit u f b l ss) :
    filled (GoodSlab u f b) (l/200) (b.h/200) (puzzle f b l ss) ∧
    ((puzzle f b l ss).map Tile.score).sum=revenue f b l ss := by
  induction ss generalizing l with
  | nil =>
    have e : l=b.h := by simpa [fit] using h
    subst l;exact ⟨rfl,rfl⟩
  | cons w ss ih =>
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,b'⟩ := ih (hl.trans h.1.1) h.2
    refine ⟨⟨rfl,slab_sound _ hl h.1.1,⟨l,w.h,w.how,h.1.2,rfl⟩,a⟩,?_⟩
    rw [puzzle,List.map_cons,List.sum_cons,b',revenue];rfl

variable {B : Profile} {p : ℕ} {g : Region}

def Fixed.pays (f : Fixed) (B : Profile) (p : ℕ) (g : Region) :=
  ∀ (b : Band), b.toStrip∈B.all → ∀ l h (m : Method), ready (second B) f b l h m →
    ∀ z : ℚ, b.toStrip.inside z → (l:ℚ)/200≤z → z<h/200 →
      Admits B p g 0 b.toStrip z (estimate f b m/60)

theorem grants (f : Still (second B)) (ok : f.body.spec.pays B p g) :
    Enough B p g 0 ((f.body.price:ℝ)/S) := by
  let u := f.body
  have h : u.second=second B ∧ u.rows.map FixedRow.band=program (second B) :=
    of_decide_eq_true f.scheduled
  have keys : u.rows.map (fun a => a.band.toStrip) = B.all := by
    rw [← ordinary_bands B,← h.2,List.map_map];rfl
  let paint (a : FixedRow) := puzzle u.spec a.band a.band.l a.parts
  let earn (a : FixedRow) := revenue u.spec a.band a.band.l a.parts
  have good := Bool.and_eq_true_iff.mp u.certified
  refine gather u.rows (fun a => a.band.toStrip) (fun a => (paint a).map Tile.item)
    (fun a => (earn a:ℝ)) keys ?_ ?_
  · intro a ha
    have hd : a.band.toStrip∈B.all := keys ▸
      (List.mem_map.mpr ⟨a,ha,rfl⟩ : a.band.toStrip∈u.rows.map fun v => v.band.toStrip)
    have hfit : fit (second B) u.spec a.band a.band.l a.parts := by
      rw [← h.1];exact List.all_eq_true.mp good.1 a ha
    obtain ⟨valid,v⟩ := puzzle_valid (l:=a.band.l) (B.band_info _ hd).1 hfit
    refine ⟨⟨valid.valid le_rfl le_rfl,?_⟩,?_⟩
    · intro s z hz E _ _ _ t τ e v W R K _ _ P O b x h₁ r h₂
      obtain ⟨w,⟨l,h',m,prior,eq⟩,lb,ub,vw⟩ := valid.chosen hz.1 hz.2
      subst w
      change active ((puzzle _ _ _ _).map _) z ≤ _
      rw [vw]
      have w := (ok a.band hd l h' m prior z hz lb ub) s e W O b x h₁ r h₂
      have d := (Rat.cast_le (K:=ℝ)).mpr w
      push_cast at d
      exact d
    · unfold earn;rw [← v];exact valid.cash
  · rw [mul_div_cancel₀ _ ABC3.Directed.positive.ne']
    have a := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true good.2)
    rw [Int.cast_list_sum,List.map_map] at a
    exact a

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Period
noncomputable section

variable {M : Anchor} {b : Band} {c : Charge} {l : ℕ} {s : Slice}
theorem factor_pos (M : Anchor) : 0 < M.factor := Nat.succ_le_iff.mp (le_max_left _ _)
theorem den_pos (M : Anchor) : 0 < M.den := Nat.mul_pos (by decide) (factor_pos _)
theorem end_eq (M : Anchor) (k : ℕ) :
    (↑(k*M.factor):ℚ)/M.den=k/200 := by
  have e := factor_pos M
  rw [Nat.cast_mul,Anchor.den,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

def fragment (M : Anchor) (b : Band) (c : Charge) (l : ℕ) (s : Slice) : Tile :=
  ⟨(stroke M b c l s).areaPiece M.den,Line.pay M.den (stroke M b c l s)⟩

def tiles (M : Anchor) (b : Band) (c : Charge) : ℕ → List Slice → List Tile
 | _, [] => []
 | i, r::rs => fragment M b c i r :: tiles M b c r.h rs

def fromWitness (M : Anchor) (b : Band) (c : Charge) (t : Tile) :=
  ∃ l s, admissible M b l s ∧ t=fragment M b c l s

theorem tiles_ok (c : Charge) {ss : List Slice} (hl : 0<l) (h : well M b l ss) :
    filled (fromWitness M b c) (l/M.den) (b.h/200) (tiles M b c l ss) ∧
    ((tiles M b c l ss).map Tile.score).sum=income M b c l ss := by
  induction ss generalizing l with
  | nil =>
    have e : l=b.h*M.factor := by simpa [well] using h
    subst l;exact ⟨end_eq _ _,rfl⟩
  | cons w ss ih =>
    obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp h
    have m : l<w.h := by
      simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at r
      exact r.1.1.1.1
    obtain ⟨a,v⟩ := ih (hl.trans m) t
    have u : (fragment M b c l w).sound :=
      ⟨Line.cont _ _,div_lt_div_of_pos_right (Nat.cast_lt.mpr m)
        (by exact_mod_cast den_pos M : (0:ℚ)<M.den),Line.lower (den_pos M) hl m⟩
    refine ⟨⟨rfl,u,⟨l,w,r,rfl⟩,a⟩,?_⟩
    rw [tiles,List.map_cons,List.sum_cons,v,income];rfl

def hat (b : Band) (z : ℚ) := min (z/12) ((b.width:ℚ)-z/12)
def extension (d : Strip) (r : ℚ) : H.Piece :=
  ⟨d.start,d.stop,fun z => (r:ℝ)*(d.k*tent d.i z)⟩

theorem extend_value {d : Strip} (hd : 0<d.l) (u : d.l < d.h) (r : ℚ) :
    (extension d r).value=r*d.ref := by
  simp only [extension,H.Piece.value,Strip.start,Strip.stop,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_ofNat]
  rw [area.scale,area.scale]
  exact congrArg ((r:ℝ)*·) (area.tent_eq hd u.le)

theorem extend_read (r : ℚ) {z : ℚ} (hz : b.toStrip.inside z) :
    (extension b.toStrip r).atRat z= (↑(r*b.k*hat b z):ℝ) := by
  rw [extension,H.Piece.atRat,ite_eq_left (show b.toStrip.start ≤ z ∧ z<b.toStrip.stop from hz)]
  simp only [hat,Band.toStrip,Band.width,tent,Rat.cast_mul,Rat.cast_natCast,Rat.cast_min,
    Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,mul_assoc]
  push_cast; rfl

variable {B : Profile} {p : ℕ} {g : Region} {q r : ℚ}
def Anchor.pays (M : Anchor) (B : Profile) (p : ℕ) (g : Region) (q r : ℚ) (di : Bool) :=
  ∀ b : Band, b.toStrip ∈ B.all →
    ∀ l : ℕ, ∀ s, admissible M b l s →
    ∀ z : ℚ, b.toStrip.inside z → l ≤ z*M.den → z*M.den < s.h →
      Admits B p g q b.toStrip z (r*b.k*hat b z+
        (stroke M b ((factors M.p).get b.i di) l s).atPoint M.den z)

def allocation (M : Anchor) (r : ℚ) (u : Plan) : List H.Piece :=
  extension u.band.toStrip r :: (tiles M u.band u.grade (u.band.l*M.factor) u.parts).map Tile.item

theorem from_plan {di : Bool} (ok : M.pays B p g q r di) (a : Plan)
    (hd : a.band.toStrip∈B.all) (e : a.grade=(factors M.p).get a.band.i di)
    (live : a.ready M) :
    AtBand B p g q a.band.toStrip (allocation M r a) ∧
    (a.value M:ℝ) + S*((r:ℝ)*a.band.toStrip.ref) ≤ S*receipts (allocation M r a) := by
  have hl : 0<a.band.l := (B.band_info _ hd).1
  have hu := (B.band_info _ hd).2.1
  obtain ⟨valid,v⟩ := tiles_ok (M:=M) (b:=a.band) a.grade (Nat.mul_pos hl (factor_pos _)) live
  rw [end_eq] at valid
  have f : (extension a.band.toStrip r).valid a.band.toStrip := by
    refine ⟨le_rfl,?_,le_rfl,?_⟩
    · unfold extension Strip.start Strip.stop;dsimp only;gcongr
    · unfold extension tent;dsimp only;fun_prop
  constructor
  · constructor
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|h
      · exact f
      · exact valid.valid le_rfl le_rfl w h
    intro sign z hz E _ _ _ t τ e₀ v W R K _ _ P O b x h₁ s h₂
    obtain ⟨w,⟨l,part,j,eq⟩,lb,ub,h⟩ := valid.chosen hz.1 hz.2
    subst w
    have m := (Line.lie (u:=stroke M a.band a.grade l part) (den_pos M)).mp ⟨lb,ub⟩
    have u := (ok _ hd l part j _ hz m.1 m.2) sign e₀ W O b x h₁ s h₂
    rw [← e] at u
    have d := (Rat.cast_le (K:=ℝ)).mpr u
    push_cast at d
    unfold allocation
    rw [show ∀ X Y, active (X::Y) z=X.atRat z+active Y z from fun _ _ => rfl,
      h,extend_read _ hz]
    dsimp only [fragment]
    rw [← Line.cast]
    push_cast;exact d
  · unfold allocation
    have c := valid.cash
    rw [v] at c
    rw [show ∀ X Y, receipts (X::Y)=X.value+receipts Y from fun _ _ => rfl,
      extend_value hl hu,mul_add,add_comm]
    exact add_le_add le_rfl c

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Period Real
noncomputable section

variable {B : Profile} {p : ℕ} {g : Region} {q r : ℚ}

theorem moving {di : Bool} (u : Moving (second B) di) (ok : u.body.gear.pays B p g q r di) :
    Enough B p g q ((u.body.price:ℝ)/S + r*(B.mu+2*log 2/12)) := by
  let t := u.body
  have sc := u.scheduled
  simp only [Book.scheduled,Bool.and_eq_true,decide_eq_true_eq] at sc
  have keys : t.rows.map (fun a => a.band.toStrip)=B.all := by
    rw [← ordinary_bands B,← sc.1,List.map_map]
    rfl
  have good := Bool.and_eq_true_iff.mp t.checked
  refine gather t.rows (fun a => a.band.toStrip) (allocation t.gear r)
    (fun a => (a.value t.gear:ℝ) + S*((r:ℝ)*a.band.toStrip.ref)) keys ?_ ?_
  · intro a h
    have m : a.band.toStrip∈B.all := by rw [← keys];exact List.mem_map.mpr ⟨a,h,rfl⟩
    exact from_plan ok a m (of_decide_eq_true (List.all_eq_true.mp sc.2 a h))
      (List.all_eq_true.mp good.1 a h)
  · rw [mul_add,mul_div_cancel₀ _ ABC3.Directed.positive.ne',List.sum_map_add,
      Profile.mu,sub_add_cancel,← keys,List.map_map]
    apply add_le_add
    · have h := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true good.2)
      rw [Int.cast_list_sum,List.map_map] at h
      exact h
    · rw [List.sum_map_mul_left,List.sum_map_mul_left]
      exact le_rfl

end
end ABC3.Twelve.FiniteCost

