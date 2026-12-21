import ABC3.TwelveGain

namespace ABC3.Twelve.FiniteCost
open Period

def recovery (M : Anchor) (s : Slice) : ℚ := if s.mode<2 then 0 else fix M.d
def radius (M : Anchor) (b : Band) : ℚ :=
  if b.k=1 ∨ M.clipped then 0 else unpack (M.tau b.k)

def rest (k : ℕ) (t x τ d : ℚ) :=
  ((k:ℚ)-1)*pivot t x + min 0 (max d |t-x|-τ)

def distance (M : Anchor) (s : Slice) (x : ℚ) : ℚ :=
  if s.mode=0 then fix M.t-2*x else if s.mode=1 then 2*x-fix M.t else fix M.d

variable {M : Anchor} {b : Band} {l : ℕ} {s : Slice} {z : ℚ}
def shiftPart (M : Anchor) (z : ℕ) := min (M.half z) (M.depth-M.half z)
def lossPart (M : Anchor) (b : Band) (s : Slice) (z : ℕ) : ℤ :=
  let x := M.half z
  let u := if s.mode=0 then M.depth-2*x else if s.mode=1 then 2*x-M.depth else M.cost
  if b.k=1 ∨ M.clipped then 0 else min 0 (u-M.tau b.k)

theorem unpack_shift (M : Anchor) (n : ℕ) : unpack (shiftPart M n) =
    min (unpack (M.half n)) (fix M.t-unpack (M.half n)) := by
  rw [shiftPart,unpack_min,unpack_sub,Anchor.depth,unpack60]

theorem rest_split (M : Anchor) (b : Band) (l : ℕ) (s : Slice) (z : ℚ) :
    chord M l s.h z (remainder M b s) =
    (b.k-1:ℚ)*chord M l s.h z (shiftPart M) + chord M l s.h z (lossPart M b s) := by
  have eq (n : ℕ) : unpack (remainder M b s n) =
      (b.k-1:ℚ)*unpack (shiftPart M n) + unpack (lossPart M b s n) := by
    change unpack (((b.k:ℤ)-1)*shiftPart M n + lossPart M b s n) = _
    rw [unpack_add,unpack,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,mul_div_assoc]
    rfl
  rw [chord,eq,eq,lerp_add,lerp_mul]
  rfl

theorem shift_chord (a : l<s.h) (hl : l ≤ z*M.den) (hu : z*M.den≤s.h) :
    chord M l s.h z (shiftPart M) ≤ pivot (fix M.t) (z*fix M.w/6) := by
  apply le_min
  · simpa only [zero_add,one_mul] using chord_le (f:=shiftPart M) a hl hu 0 1
      (fun n => by rw [unpack_shift,zero_add,one_mul];exact min_le_left _ _)
  · simpa only [neg_one_mul,← sub_eq_add_neg] using chord_le (f:=shiftPart M) a hl hu
      (fix M.t) (-1) (fun n => by rw [unpack_shift,neg_one_mul,← sub_eq_add_neg];exact min_le_right _ _)

theorem loss_chord (a : l<s.h) (hl : l ≤ z*M.den) (hu : z*M.den≤s.h) (b : Band) :
    chord M l s.h z (lossPart M b s) ≤
      min 0 (max (recovery M s) |fix M.t-z*fix M.w/6| - radius M b) := by
  by_cases clip : b.k=1 ∨ M.clipped
  · simp [chord,lossPart,clip,radius,unpack]
  have y (n : ℕ) : unpack (lossPart M b s n) =
      min 0 (distance M s (unpack (M.half n))-radius M b) := by
    simp only [lossPart,radius,ite_eq_right clip,unpack_min,unpack_sub,distance]
    have u : unpack 0=0 := by simp [unpack]
    rw [u]
    split_ifs <;> simp only [unpack_sub,unpack_twice,Anchor.cost,Anchor.depth,unpack60]
  apply le_min
  · simpa using chord_le (f:=lossPart M b s) a hl hu 0 0
      (fun n => by rw [y];simp)
  have upper (n : ℕ) := (y n).le.trans (min_le_right _ _)
  have u := le_max_right (recovery M s) |fix M.t-z*fix M.w/6|
  by_cases e : s.mode=0
  · have r := chord_le (f:=lossPart M b s) a hl hu (fix M.t-radius M b) (-2)
      (fun n => by specialize upper n; rw [distance,ite_eq_left e] at upper;linarith only [upper])
    linarith only [r,u,le_abs_self (fix M.t-z*fix M.w/6)]
  by_cases f : s.mode=1
  · have r := chord_le (f:=lossPart M b s) a hl hu (-fix M.t-radius M b) 2
      (fun n => by specialize upper n; rw [distance,ite_eq_right e,ite_eq_left f] at upper;
                   linarith only [upper])
    linarith only [r,u,neg_le_abs (fix M.t-z*fix M.w/6)]
  have g : recovery M s=fix M.d := by rw [recovery,ite_eq_right (by omega : ¬s.mode<2)]
  have r := chord_le (f:=lossPart M b s) a hl hu (fix M.d-radius M b) 0
    (fun n => by simpa [distance,e,f] using upper n)
  rw [g]
  rw [zero_mul,add_zero] at r
  exact r.trans (sub_le_sub (le_max_left _ _) le_rfl)

theorem rest_chord (a : l<s.h) (hl : l ≤ z*M.den) (hu : z*M.den≤s.h) (h : 1≤b.k) :
    chord M l s.h z (remainder M b s) ≤
    rest b.k (fix M.t) (z*fix M.w/6) (radius M b) (recovery M s) := by
  rw [rest_split,rest]
  exact add_le_add (mul_le_mul_of_nonneg_left (shift_chord a hl hu)
    (sub_nonneg.mpr (by exact_mod_cast h))) (loss_chord a hl hu _)

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period
variable {k : ℕ} {t w z a r d : ℚ}

theorem pivot_abs (t x : ℚ) : pivot t x=t/2-|t-x|/2 := by
  unfold pivot
  rcases le_total x t with h|h
  · rw [min_eq_left (by linarith : x/2 ≤ t-x/2), abs_of_nonneg (by linarith : 0 ≤ t-x)]
    ring
  · rw [min_eq_right (by linarith : t-x/2 ≤ x/2), abs_of_nonpos (by linarith : t-x ≤ 0)]
    ring

theorem lip {u v t r L : ℚ} (h : 1/2 ≤ L) (d : ℚ) (a : u-v ≤ t) (b : v-u ≤ t) :
    min 0 (max d u-r) - L*u - L*t ≤ min 0 (max d v-r) - L*v := by
  have g := mul_le_mul_of_nonneg_left b (by linarith : 0≤L)
  by_cases e : u ≤ v
  · have m := min_le_min_left (0:ℚ) (sub_le_sub (max_le_max_left d e) (le_refl r))
    linarith
  have p : min 0 (max d u-r) ≤ min 0 (max d v-r)+(u-v) := by
    rw [← min_add_add_right]
    apply le_min
    · linarith [min_le_left (0:ℚ) (max d u-r)]
    · apply le_trans (min_le_right _ _)
      have q : max d u≤max d v+(u-v) := by
        apply max_le <;> linarith [le_max_left d v,le_max_right d v]
      linarith only [q]
  have s := mul_le_mul_of_nonneg_left (show (1:ℚ)≤2*L by linarith)
    (show 0≤u-v by linarith)
  have k := mul_le_mul_of_nonneg_left a (by linarith : 0≤L)
  linarith

theorem extend {b : Band} (hk : 2≤b.k) (hi : b.i=0) (ha : 0≤a) (d r : ℚ) :
    rest b.k t (z*w/6) r d + a*((b.k:ℚ)-1)*hat b z ≤
    rest b.k (t+a) (z*(w+a)/6) r d := by
  let u := t-z*w/6
  let v := t+a-z*(w+a)/6
  have e : |v-u| = a*|1-z/6| := by
    rw [show v-u = a*(1-z/6) by unfold v u;ring,abs_mul,abs_of_nonneg ha]
  have c : 1/2≤((b.k:ℚ)-1)/2 := by
    have : (2:ℚ)≤b.k := by exact_mod_cast hk
    linarith
  have f : |u|-|v|≤a*|1-z/6| := by
    rw [← e,abs_sub_comm v];exact abs_sub_abs_le_abs_sub _ _
  have g : |v|-|u|≤a*|1-z/6| := by
    rw [← e];exact abs_sub_abs_le_abs_sub _ _
  have y := lip (r:=r) c d f g
  have q : hat b z=1/2-|1-z/6|/2 := by
    have p := pivot_abs 1 (z/6)
    rw [hat,Band.width,hi]
    norm_num
    unfold pivot at p
    rw [show z/6/2=z/12 by ring] at p
    exact p
  unfold rest
  rw [pivot_abs,pivot_abs,q]
  unfold u v at y
  linarith only [y]

theorem rest_single (t x d : ℚ) : rest 1 t x 0 d=0 := by
  simp [rest]

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {M : Anchor} {u : Band} {s : Slice} {x : R} {a t w v T : ℚ}
  {pre : R → R → Prop} {r : ℕ → ℚ}

structure Anchor.Fits (M : Anchor) (p : ℕ) (di clip : Bool) (s t A C r : ℚ) : Prop where
  small : special p
  base : M.p=p
  step_eq : fix M.d=step p
  active : 0<fix M.t
  change : 0≤r
  start : t=fix M.t+r
  power : fix (reach p di)≤s
  enough : fix (slope p di)≤t
  losses : A=fix M.loss1 ∧ C=fix M.loss2
  lower : fix M.d ≤ fix M.loss1
  order : 2*fix M.loss1≤fix M.loss2
  specialCase : M.clipped → fix M.w+r=0 ∧ clip=true

theorem radius_eq (m : 2≤u.k) (hc : M.clipped=false) :
    radius M u=if u.k=2 then fix M.loss1 else fix M.loss2 := by
  rw [radius,ite_eq_right (by simp [hc];omega : ¬ (u.k=1 ∨ M.clipped)),Anchor.tau]
  simp only [ite_eq_right (by omega : u.k≠1)]
  split <;> rw [unpack60]

theorem combine_loss {r d z : ℚ} (h : d≤r) :
    min 0 (z-r)+max 0 (d-z)=min 0 (max d z-r) := by
  rcases le_total d z with a|a
  · rw [max_eq_right a,max_eq_left (by linarith : d-z≤0),add_zero]
  · rw [max_eq_left a,max_eq_right (by linarith : 0≤d-z),min_eq_right (by linarith : z-r≤0),
       min_eq_right (by linarith : d-r≤0)]
    ring

theorem rest_eq (_h : Normal u.k) (m : 2≤u.k)
    (hc : M.clipped=false) (hb : fix M.d≤fix M.loss1) (h2 : 2*fix M.loss1≤fix M.loss2)
    (d : ℚ) (d1 : d≤fix M.d) :
    rest u.k t w (radius M u) d =
    isolated u.k t w (fix M.loss1) (fix M.loss2) - pivot t w + max 0 (d-|t-w|) := by
  have v := fix_nn M.d
  have b : d≤radius M u := by rw [radius_eq m hc];split <;> linarith
  have e : relativeLoss u.k |t-w| (fix M.loss1) (fix M.loss2) =
      min 0 (|t-w|-radius M u) := by
    rw [radius_eq m hc,relativeLoss,ite_eq_right (by omega : u.k≠1)]
    split <;> rfl
  rw [rest,isolated,e,← combine_loss (z:=|t-w|) b]
  ring

theorem layers_paid (h : Normal u.k) (m : 2≤u.k)
    (full : P.Full) (v : P.ord x=t) (ht : 0<t)
    (read : P.Reads pre (P.T (w/2)) (P.T (-(w/2))*x) u.k r)
    (f : a ≤ r 0) (dec : P.Decay x t (fix M.loss1) (fix M.loss2))
    (hb : fix M.d≤fix M.loss1) (h2 : 2*fix M.loss1≤fix M.loss2)
    (low : 2≤s.mode → ∃ q : ℚ, fix M.d ≤ (q-1)*t ∧
      ∀ X Y, X∈P.S → Y∈P.S → pre X Y → P.At (min (fix M.d) (max 0 (q*t-w))) X)
    (exception : M.clipped → w=0 ∧ P.Jet x 0 0 0) :
    a+rest u.k t w (radius M u) (recovery M s) ≤ amount u.k r := by
  by_cases clip : M.clipped
  · obtain ⟨rfl,j⟩ := exception clip
    simp only [zero_div,neg_zero,P.Tzero,one_mul] at read
    have e := read.bound h full (q:=0) (by simp) (y:=x) (by simp) j le_rfl
      (P.depth_zero _ _ _) (δ:=a) (by simpa using f)
    have q : radius M u=0 := by simp [radius,clip]
    have g : pivot t 0=0 := by simp [pivot,min_eq_left ht.le]
    have p : min 0 (max (recovery M s) |t-0|-(0:ℚ))=0 :=
      min_eq_left (by rw [sub_zero];exact (abs_nonneg _).trans (le_max_right _ _))
    rw [rest,q,p,g]
    simpa [loss] using e
  have c := Bool.eq_false_iff.mpr clip
  have gain : pivot t w+(a-pivot t w) ≤ r 0 := by simpa using f
  by_cases hi : s.mode<2
  · have e := read.isolated full h dec v (fix_nn _) h2 gain
    rw [recovery,ite_eq_left hi,rest_eq h m c hb h2 _ (fix_nn _),
      max_eq_left (by linarith [abs_nonneg (t-w)] : 0-|t-w|≤0)]
    linarith only [e]
  obtain ⟨q,hq,w'⟩ := low (by omega)
  have e := read.central_gain full h m dec v (fix_nn _) h2 w' gain
  rw [min_eq_left hq,min_eq_left hb] at e
  rw [recovery,ite_eq_right hi,rest_eq h m c hb h2 _ le_rfl]
  linarith only [e]

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}

variable {b : Band} {s : Slice} {a : ℚ}
  {O' : W.Orbit (e.localPi p) (b.toStrip.label sg) P}

theorem center_slot (sp : special p) (hp : M.p=p) (hd : fix M.d=step p)
    (a₀ : center M b l s) (lo : l ≤ z*M.den) (hi : z*M.den < s.h)
    (b₀ : b.toStrip∈B.all) (mode : 2≤s.mode) (hw : 0≤w)
    (ht : fix M.t ≤ T) (pos : 0<T) (val : W.V.ν (x-1)=T) :
    ∃ q : ℚ, fix M.d ≤ (q-1)*T ∧
      ∀ X Y, X∈P.S → Y∈P.S → column O' B true inv x z w X Y →
        P.At (min (fix M.d) (max 0 (q*T-w))) X := by
  let u := s.mode-2
  simp only [center,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,
    not_lt_of_ge mode,false_or] at a₀
  obtain ⟨pr,_,cost⟩ := a₀
  have qpos : 0<ratio p u := pow_pos W.V.pos _
  have q1 : (1:ℚ)≤ratio p u := by exact_mod_cast qpos
  refine ⟨ratio p u,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr q1))
    have h := (Nat.cast_le (α:=ℚ)).mpr cost
    rw [hp] at h
    change (M.d:ℚ) ≤ ↑((ratio p u-1)*M.t:ℕ) at h
    rw [Nat.cast_mul,Nat.cast_sub qpos,Nat.cast_one] at h
    unfold fix;linarith only [h]
  · intro X Y hX hY col
    have v := (early_columns (X:=⟨X,hX⟩) (Y:=⟨Y,hY⟩) hp sp b₀ hw val pos pr lo hi col).1
    have r := (low_primary (X:=⟨X,hX⟩) (Y:=⟨Y,hY⟩) hp sp b₀ pr lo hi col).1
    rcases le_total 0 ((ratio p u:ℚ)*T-w) with h|h
    · have g := Cover.prior_eval O' r ⟨X,hX⟩ v
      change P.At (min (step p) ((ratio p u:ℚ)*(T-w/ratio p u))) X at g
      rwa [hd,max_eq_right h,← show (ratio p u:ℚ)*(T-w/ratio p u)=ratio p u*T-w by
        rw [mul_sub,mul_div_cancel₀ _ (by linarith : (ratio p u:ℚ)≠0)]]
    · rw [max_eq_left h,min_eq_right (fix_nn _)]
      exact Slot.integral_at hX

theorem rest_total_bound (hd : b.toStrip∈B.all) (adm : admissible M b l s)
    (lo : l ≤ z*M.den) (hi : z*M.den < s.h) (ha : 0≤a) :
    chord M l s.h z (remainder M b s)+a*((b.k:ℚ)-1)*hat b z ≤
      rest b.k (fix M.t+a) (z*(fix M.w+a)/6) (radius M b) (recovery M s) := by
  have hb : 1 ≤ b.k := (strip_normal hd).1
  have h1 := rest_chord (M:=M) (admissible_spec adm).1.1 lo hi.le hb
  apply (add_le_add h1 (le_refl _)).trans
  by_cases h : b.k=1
  · rw [show radius M b=0 by simp [radius,h],h,rest_single,rest_single];simp
  exact extend (by omega) (strip_primary hd h).1 ha _ _

theorem single_rest (b : Band) (h : b.k=1) (M : Anchor) (T w : ℚ) (s : Slice) :
    rest b.k T w (radius M b) (recovery M s)=0 := by
  rw [show radius M b=0 by simp [radius,h],h,rest_single]

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}

variable {b : Band} {s : Slice} {a S' A C : ℚ} {di clip : Bool} {r : ℕ → ℚ}
  {O' : W.Orbit (e.localPi p) (b.toStrip.label sg) P}

theorem shifted_layers {u' : ℚ} (ok : M.Fits p di clip S' T A C a)
    (hd : b.toStrip∈B.all) (ad : admissible M b l s)
    (lo : l ≤ z*M.den) (hi : z*M.den < s.h)
    (wp : 0≤w) (ex : M.clipped → w=0)
    (val : W.V.ν (x-1)=T) (j : O'.lift.D (x-1) T A C)
    (cl : clip → O'.lift.J x)
    (read : alignedRead O' B true inv x z w b.toStrip r)
    (f : u'≤r 0) :
    u' + rest b.k T w (radius M b) (recovery M s) ≤ amount b.k r := by
  have kn : Normal b.k := strip_normal hd
  by_cases hk : b.k=1
  · rw [single_rest b hk M T w s,add_zero,hk,amount,ite_eq_left rfl];exact f
  have hi₀ : b.i=0 := (strip_primary hd hk).1
  have hj₀ : b.j=1 := (strip_primary hd hk).2
  have a₀ := (show fix M.t ≤ T by rw [ok.start];exact le_add_of_nonneg_right ok.change)
  have pos := ok.active.trans_le a₀
  have v := close_value val pos
  let sg' := sg ^^ inv
  have dec := j.oriented v pos.le (by rw [ok.losses.1];exact fix_nn _)
    (by rw [ok.losses.1,ok.losses.2];exact ok.order) sg'
  rw [ok.losses.1,ok.losses.2] at dec
  have rd : incoming O'.lift (column O' B true inv x z w) w (splitRow true sg' b.j b.i x) b.k r :=
    read
  rw [hj₀,hi₀] at rd
  have wr := rd.primary (d:=b.toStrip) val pos
  refine layers_paid kn (by unfold Period.Normal at kn;omega) O'.lift.full
    ((O'.lift.val _).trans (orient_val sg' val pos)) pos wr f dec ok.lower ok.order ?_ ?_
  · intro mode
    exact center_slot ok.small ok.base ok.step_eq (admissible_spec ad).2.2.2
      lo hi hd mode wp a₀ pos val
  · intro c
    exact ⟨ex c,((cl (ok.specialCase c).2).oriented v sg').sub O'.lift.one⟩

theorem Anchor.Fits.pays (ok : M.Fits p di clip S' T A C a) (B : Profile) :
    M.pays B p (.shifted S' T A C clip) (fix M.w+a) a di := by
  intro b hd l s h z hz lo hi sign E _ _ _ t τ e v W R K _ _ P O inv x hx r read
  simp only [Region.holds,div_one] at hx
  obtain ⟨top,val,j,cl⟩ := hx
  have hp := ok.small
  have ht := ok.active.trans_le (show fix M.t≤T by rw [ok.start];exact le_add_of_nonneg_right ok.change)
  have u := close_value val ht
  have hj := Table.strip_listed B hd
  have l₁ := high_vertical hp di hj (sign ^^ inv) u
    ((show W.V.At S' (x^12-1) from top.ge).weaken ok.power)
  have l₂ := transverse hp di hj ok.enough (show W.V.At T (x-1) from val.ge) (sign ^^ inv)
  let c := (factors M.p).get b.i di
  have l₂' : W.V.At (b.width*(fix M.t+a)+fix c.extra)
      (splitRow true (sign ^^ inv) b.j b.i x).2 := by
    rw [← ok.start];unfold c;rw [ok.base];exact l₂
  have f := Anchor.first_le (O:=O) (c:=c) hp ok.base ok.step_eq h lo hi ok.active ok.change hd hz
    (ok.start ▸ val) read (by unfold c;rw [ok.base];exact l₁) l₂'
  have op := period_base O
  have wp := div_nonneg (mul_nonneg (strip_pos hd hz).le (add_nonneg (fix_nn M.w) ok.change))
    (show (0:ℚ)≤6 by norm_num)
  have g := shifted_layers ok hd h lo hi wp
    (fun t => by rw [(ok.specialCase t).1,mul_zero,zero_div]) val (j O.lift op)
    (fun z => cl z O.lift op) read f
  rw [ok.start] at g
  have t' := rest_total_bound hd h lo hi ok.change
  have eq : scaleOrder (.shifted S' T A C clip) b.toStrip=0 := by simp [scaleOrder,Region.content]
  rw [eq,mul_zero,zero_add,stroke_split]
  change _ ≤ amount b.k r
  unfold first c at g
  linarith only [g,t']

end
end ABC3.Twelve.FiniteCost

