import ABC3.TwelveLedgerProof
import ABC3.TwelveOrders

namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}


def normalSide (p j u : ℕ) := j%mod p == (rep u * ratio p u)%mod p

def token (p j : ℕ) (sg : Bool) (u : ℕ) : Lag :=
  ⟨(position (rep u),sg ^^ !(normalSide p j u)),lag u⟩

theorem names_of {j : ℕ} (h : related p j u) : rep u∈names := by
  simp only [related,decide_eq_true_eq] at h
  simpa [names] using h.1

theorem same_mod (hp : special p) : conductor p=mod p := by
  rcases hp with rfl|rfl <;> rfl

theorem linked (W : Completion e.fields p v) (hp : special p) (hd : d∈B.all)
    (rel : related p d.j u) (sg : Bool) :
    W.prior (d.label sg) (token p d.j sg u) := by
  have a := B.strip_name _ hd
  have b := names_of rel
  simp only [related,decide_eq_true_eq] at rel
  rw [Cover.prior_iff]
  constructor
  · change 0 < lag u ∨ lag u=0 ∧
      ABC3.Twelve.rep (position (rep u)) < ABC3.Twelve.rep (position d.j)
    rw [rep_position b,rep_position a]
    omega
  · apply (signed_follow W.V.prime (ratio p u) d.j (rep u) sg (!(normalSide p d.j u))).mpr
    cases q : normalSide p d.j u
    · rw [Bool.not_false,aligned_neg W.V.prime a b,same_mod hp,Nat.dvd_iff_mod_eq_zero]
      exact rel.2.2.resolve_left (fun h => by simp [normalSide,h] at q)
    · rw [Bool.not_true,aligned_pos a b,same_mod hp]
      exact eq_of_beq q

theorem primary_use (B : Profile) {j : ℕ} (a : (j:ℚ)≤z) (b : z<12-j) (hj : j∈names) :
    ∃ d∈B.bands j, d.inside z ∧ d.i=0 := by
  apply B.from_span (Nat.zero_le _)
  · simp [Profile.start];linarith
  · have g : j < 12 := (Table.range (show Table.listed j 0 from ⟨hj,Nat.zero_le _⟩)).2
    simp [Profile.stop]
    rw [Nat.cast_sub (by omega : j*200 ≤ 2400)]
    push_cast;linarith

theorem primary_span (hp : M.p=p) (prime : Nat.Prime p) (a : prior M d.j l h u)
    (lo : (l:ℚ)≤z*M.den) (hi : z*M.den<h) :
    (rep u:ℚ)≤z/ratio p u ∧ z/ratio p u<12-rep u := by
  simp only [prior,hp,Bool.and_eq_true,decide_eq_true_eq] at a
  have hq : 0 < (ratio p u:ℚ) := by exact_mod_cast pow_pos prime.pos (lag u)
  have hd : 0 < (M.den:ℚ) := by exact_mod_cast den_pos M
  have hy := names_of a.1
  have yi : rep u ≤ 12 := (Table.range
    (show Table.listed (rep u) 0 from ⟨hy,Nat.zero_le _⟩)).2.le
  constructor
  · rw [le_div_iff₀ hq,← mul_le_mul_iff_left₀ hd]
    apply le_trans _ lo
    rw [mul_comm,mul_comm (rep u:ℚ),← mul_assoc]
    exact_mod_cast a.2.1
  · rw [div_lt_iff₀ hq,← mul_lt_mul_iff_left₀ hd]
    apply hi.trans_le
    have b := Nat.cast_le (α:=ℚ) |>.mpr a.2.2
    rw [Nat.cast_mul,Nat.cast_sub yi,Nat.cast_ofNat,Nat.cast_mul] at b
    linarith only [b]

theorem low_primary (hp : M.p=p) (sp : special p) (hd : d∈B.all) (a : prior M d.j l h u)
    (lo : (l:ℚ)≤z*M.den) (hi : z*M.den<h)
    (col : column O B true inv x z w X Y) :
    W.prior (d.label sg) (token p d.j sg u) ∧
    O.gate (token p d.j sg u) w
      (splitRow true (((token p d.j sg u).label.2) ^^ inv) (rep u) 0 x) X Y := by
  have rel := (Bool.and_eq_true_iff.mp a).1
  rw [hp] at rel
  have m := names_of rel
  have pre := linked W sp hd rel sg
  have e : ABC3.Twelve.rep (token p d.j sg u).label.1=rep u := rep_position m
  obtain ⟨a,b⟩ := primary_span hp W.V.prime a lo hi
  obtain ⟨d',s,t,r⟩ := primary_use B a b m
  have q := col X.property Y.property _ pre d' (by rwa [e]) t
  rw [e,r] at q
  exact ⟨pre,q⟩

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


theorem token_injective {a b j : ℕ} (ha : rep a∈names) (hb : rep b∈names)
    (eq : token p j sg a = token p j sg b) : a=b := by
  have m : position (rep a)=position (rep b) := congrArg (fun u => u.label.1) eq
  have v : rep a=rep b := by rw [← rep_position ha,m,rep_position hb]
  have u : lag a=lag b := congrArg Lag.s eq
  unfold rep at v;unfold lag at u;omega

theorem collect {U : List ℕ} {J : ℕ → Lag} {a : ℚ} (unique : U.Nodup)
    (inj : ∀ x∈U, ∀ y∈U, J x=J y → x=y)
    (prior : ∀ v∈U, W.prior (d.label sg) (J v))
    (cap : a≤U.length*step p)
    (low : ∀ v∈U, O.lift.view.At
      (a/(J v).power p + ((U.length-1:ℕ):ℚ)*delta p) (O.low (J v) X)) :
    P.At a X := by
  by_cases h : 0≤a
  · let S := (U.map J).toFinset
    have e : S.card=U.length :=
      (List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on unique).mpr inj)).trans
        (List.length_map J)
    apply Cover.joint_bound O (S:=S) _ h (by rwa [e])
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      rw [e];exact low w hw
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact prior w hw
  exact (Slot.integral_at X.property).weaken (le_of_not_ge h)

theorem early_columns (hp : M.p=p) (sp : special p) (hd : d∈B.all)
    (pos : 0≤w) (val : W.V.ν (x-1)=T) (tpos : 0<T)
    (a : prior M d.j l h u) (lo : (l:ℚ)≤z*M.den) (hi : z*M.den<h)
    (col : column O B true inv x z w X Y) :
    let t := token p d.j sg u
    O.lift.view.At (T-w/(ratio p u:ℚ)) (O.low t X) ∧
    O.lift.view.At (w/(ratio p u:ℚ)-T) (O.low t Y) := by
  obtain ⟨pr,r⟩ := low_primary hp sp hd a lo hi col
  obtain ⟨f,g⟩ := at_root (b:=(token p d.j sg u).label.2 ^^ inv) sp
    (names_of (Bool.and_eq_true_iff.mp a).1) val tpos
  refine ⟨r.left_unit pr pos g.ge f,?_⟩
  have b := r.right_unit pr pos (W.V.unit f).ge g
  rw [zero_add] at b
  exact b

theorem collect_x (hp : M.p=p) (sp : special p) (hd : d∈B.all)
    (pos : 0≤w) (val : W.V.ν (x-1)=T) (tpos : 0<T)
    {U : List ℕ} (nodup : U.Nodup) (law : ∀ u∈U, prior M d.j l h u)
    (lo : (l:ℚ)≤z*M.den) (hi : z*M.den<h) (col : column O B true inv x z w X Y)
    {a : ℚ} (cap : a ≤ U.length*step p)
    (max : ∀ u∈U, a ≤ (ratio p u:ℚ)*(T-((U.length-1:ℕ):ℚ)*delta p)-w) : P.At a X := by
  refine collect (O:=O) (J:=token p d.j sg) nodup (fun u hu v hv eq =>
    token_injective (names_of (Bool.and_eq_true_iff.mp (law _ hu)).1)
      (names_of (Bool.and_eq_true_iff.mp (law _ hv)).1) eq)
    (fun u hu => (low_primary hp sp hd (law u hu) lo hi col).1) cap ?_
  intro u hu
  apply (early_columns hp sp hd pos val tpos (law u hu) lo hi col).1.weaken
  have v : 0 < (ratio p u:ℚ) := by exact_mod_cast pow_pos W.V.pos (lag u)
  change a/ratio p u+_ ≤ _
  field_simp
  linarith only [max u hu]

theorem collect_y (hp : M.p=p) (sp : special p) (hd : d∈B.all)
    (pos : 0≤w) (val : W.V.ν (x-1)=T) (tpos : 0<T)
    {U : List ℕ} (nodup : U.Nodup) (law : ∀ u∈U, prior M d.j l h u)
    (lo : (l:ℚ)≤z*M.den) (hi : z*M.den<h) (col : column O B true inv x z w X Y)
    {a : ℚ} (cap : a ≤ U.length*step p)
    (max : ∀ u∈U, a ≤ w-(ratio p u:ℚ)*(T+((U.length-1:ℕ):ℚ)*delta p)) : P.At a Y := by
  refine collect (O:=O) (J:=token p d.j sg) nodup (fun u hu v hv eq =>
    token_injective (names_of (Bool.and_eq_true_iff.mp (law _ hu)).1)
      (names_of (Bool.and_eq_true_iff.mp (law _ hv)).1) eq)
    (fun u hu => (low_primary hp sp hd (law u hu) lo hi col).1) cap ?_
  intro u hu
  apply (early_columns hp sp hd pos val tpos (law u hu) lo hi col).2.weaken
  have v : 0 < (ratio p u:ℚ) := by exact_mod_cast pow_pos W.V.pos (lag u)
  change a/ratio p u+_ ≤ _
  field_simp
  linarith only [max u hu]

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost

def fix (n : ℕ) : ℚ := n/60
def unpack (x : ℤ) : ℚ := x/level

theorem least_le (u : ℤ) (f : ℕ → ℤ) (l : List ℕ) :
    least u f l ≤ u ∧ ∀ a∈l, least u f l ≤ f a := by
  induction l with
  | nil => simp [least]
  | cons x l ih =>
    rw [least]
    refine ⟨(min_le_right _ _).trans ih.1,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|v
    · exact min_le_left .. 
    · exact (min_le_right _ _).trans (ih.2 a v)

theorem unpack_mono {x y : ℤ} (h : x≤y) : unpack x ≤ unpack y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)
theorem unpack_add (x y : ℤ) : unpack (x+y)=unpack x+unpack y := by
  rw [unpack,Int.cast_add,add_div];rfl
theorem unpack_sub (x y : ℤ) : unpack (x-y)=unpack x-unpack y := by
  rw [unpack,Int.cast_sub,sub_div];rfl
theorem unpack_nat (x : ℕ) (y : ℤ) : unpack (x*y)=x*unpack y := by
  rw [unpack,Int.cast_mul,Int.cast_natCast,mul_div_assoc];rfl
theorem unpack_twice (x : ℤ) : unpack (2*x)=2*unpack x := by
  rw [unpack,Int.cast_mul,Int.cast_ofNat,mul_div_assoc];rfl
theorem unpack60 (x : ℕ) : unpack ((x:ℤ)*2400)=fix x := by
  simp only [unpack,level,fix,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,Int.cast_ofNat]
  ring
theorem unpack_min (x y : ℤ) : unpack (min x y) = min (unpack x) (unpack y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (unpack_mono h)]
  · rw [min_eq_right h,min_eq_right (unpack_mono h)]

theorem fix_pos {n : ℕ} (h : 0<n) : 0<fix n := by unfold fix; positivity
theorem fix_nn (n : ℕ) : 0≤fix n := by unfold fix;positivity

theorem half_eq (M : Anchor) (n : ℕ) :
    unpack (M.half n)=fix M.w / 12 / M.den * n := by
  unfold Anchor.half unpack fix Anchor.den Anchor.factor level
  split
  next h => simp [h]
  next h =>
    rw [max_eq_right (Nat.pos_of_ne_zero h)]
    have : 0 < M.w := by omega
    push_cast;field_simp;ring

def chord (M : Anchor) (l h : ℕ) (z : ℚ) (f : ℕ → ℤ) :=
  lerp l h (unpack (f l)) (unpack (f h)) (z*M.den)

variable {M : Anchor} {l h : ℕ} {z : ℚ}

theorem chord_le {f : ℕ → ℤ} (a : l<h) (hl : l ≤ z*M.den) (hh : z*M.den ≤ h)
    (r s : ℚ) (bound : ∀ n, unpack (f n) ≤ r+s*unpack (M.half n)) :
    chord M l h z f ≤ r+s*(z*fix M.w/6/2) := by
  have h₀ : (l:ℚ)<h := by exact_mod_cast a
  let m := s*(fix M.w/12/M.den)
  have e (n : ℕ) : unpack (f n) ≤ m*n+r := by
    apply (bound n).trans
    rw [half_eq];unfold m;exact le_of_eq (by ring)
  have j := lerp_mono h₀ hl hh (e l) (e h)
  rw [lerp_affine h₀] at j
  have k : 0<(M.den:ℚ) := by exact_mod_cast den_pos M
  refine j.trans_eq ?_
  unfold m;field_simp;ring

theorem stroke_split (M : Anchor) (b : Band) (c : Charge) (l : ℕ) (s : Slice) (z : ℚ) :
    (stroke M b c l s).atPoint M.den z =
    chord M l s.h z (lead M b c s) + chord M l s.h z (remainder M b s) := by
  simp only [stroke,Line.atPoint,value,chord,unpack,lerp,Int.cast_add]
  ring

end ABC3.Twelve.FiniteCost

