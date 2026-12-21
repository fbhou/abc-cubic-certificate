import ABC3.TwelveMotion
namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}


def useLag (p j : ℕ) (sg : Bool) (u : ℕ) := token p j sg (loc u)

theorem range_y {b : Bool} (t₀ : openLow b p d.j l h u) : y u ∈ names :=
  names_of (Bool.and_eq_true_iff.mp t₀).1

theorem maximum (B : Profile) {j : ℕ} (a : j∈names) :
    maxIndex (second B) j=B.depth j := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl <;> cases B <;> rfl

theorem trim_eq (B : Profile) : trimming (second B)=B.trim := by cases B <;> rfl

theorem low_spans (prime : p.Prime) (a : openLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200) :
    ∃ l∈B.bands (y u), l.inside (z/q p u) ∧ l.i=aux u := by
  have g := range_y a
  simp only [openLow,Bool.and_eq_true,decide_eq_true_eq,maximum B g] at a
  obtain ⟨rel,cap,c,f⟩ := a
  have qp : 0 < (q p u:ℚ) := by exact_mod_cast pow_pos prime.pos _
  apply B.from_span cap
  · rw [le_div_iff₀ qp,mul_comm,← mul_div_assoc]
    apply le_trans _ lo
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [baseLow,trim_eq] at c
    exact_mod_cast c
  · rw [div_lt_iff₀ qp,mul_comm,← mul_div_assoc]
    apply hi.trans_le
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [baseHigh,trim_eq] at f
    exact_mod_cast f

theorem access (sp : special p) (hd : d∈B.all) (a : openLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200) {flag : Bool}
    (c : column O B flag inv x z w X Y) :
    W.prior (d.label sg) (useLag p d.j sg u) ∧
    O.gate (useLag p d.j sg u) w
      (splitRow flag ((sg ^^ inv) ^^ !(same p d.j u)) (y u) (aux u) x) X Y := by
  have m := linked W sp hd (Bool.and_eq_true_iff.mp a).1 sg
  obtain ⟨l',b,v,r⟩ := low_spans W.V.prime a lo hi
  have y0 : ABC3.Twelve.rep (token p d.j sg (loc u)).label.1=y u :=
    rep_position (range_y a)
  have eq : ((token p d.j sg (loc u)).label.2 ^^ inv)=((sg ^^ inv) ^^ !(same p d.j u)) := by
    change ((sg ^^ !(same p d.j u)) ^^ inv)=_
    cases sg <;> cases inv <;> cases same p d.j u <;> rfl
  have g := c X.property Y.property _ m l' (by rwa [y0]) v
  rw [y0,r,eq] at g
  exact ⟨m,g⟩

theorem lag_power (p j : ℕ) (sg : Bool) (u : ℕ) :
    (useLag p j sg u).power p=q p u := rfl

theorem p_le_q (_prime : p.Prime) (pos : 0<ord u) : (p:ℚ)≤q p u := by
  exact_mod_cast Nat.le_self_pow pos.ne' p

theorem relative (prime : p.Prime) {a b : ℕ} (lt : ord b < ord a) :
    (p:ℚ)*q p b ≤ q p a := by
  have m := Nat.pow_le_pow_right prime.pos (show ord b+1 ≤ ord a from lt)
  rw [pow_succ'] at m
  exact_mod_cast m

theorem intermediate {a b : Lag} (ha : W.prior (d.label sg) a)
    (hb : W.prior (d.label sg) b)
    (lt : b.s<a.s) (v : O.lift.view.At T (O.low a X)) (ht : 0≤T) :
    O.lift.view.At (min (step p) (a.power p*T/b.power p)) (O.low b X) := by
  let B : P.S := ⟨P.T (a.power p*T),P.bracket _ (mul_nonneg (by positivity) ht)⟩
  have d0 := Lag.pos W.V.prime a
  have e : O.lift.view.ν (O.low a B)=T := by
    change P.v _=_
    rw [O.shift a ha _ (mul_nonneg (by positivity) ht),mul_div_cancel_left₀ _ (by exact_mod_cast d0.ne' : (a.power p:ℚ)≠0)]
  obtain ⟨f,k⟩ := Cover.prior_dvd O a ha (x:=X) (y:=B) (e.le.trans v) (O.lift.view.nz e)
  obtain ⟨r,h⟩ := (O.ker a ha _).mp (show O.low a (X-B*f)=0 by rw [map_sub,k,sub_self])
  have eq : X=O.gen a*r+B*f := by rw [← h,sub_add_cancel]
  have val : O.lift.view.ν (O.low b (O.gen a))=(step p:WithTop ℚ) := by
    change P.v _=_
    rw [O.cross b hb a ha (by rintro rfl;omega),Completion.contact,ite_eq_right lt.ne,
      Nat.sub_eq_zero_of_le lt.le,pow_zero,div_one,Cover.ramification W];rfl
  have beta : O.lift.view.ν (O.low b B)=↑(a.power p*T/b.power p:ℚ) :=
    O.shift b hb _ (mul_nonneg (by positivity) ht)
  rw [eq,map_add,map_mul,map_mul]
  exact (((show O.lift.view.At _ _ from val.ge).right (O.low_at hb r)).weaken (min_le_left _ _)).add
    (((show O.lift.view.At _ _ from beta.ge).right (O.low_at hb f)).weaken (min_le_right _ _))

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period

def units (z : ℤ) : ℚ := z/60
theorem units_add (x y : ℤ) : units (x+y)=units x+units y := by simp [units,add_div]
theorem units_min (x y : ℤ) : units (min x y)=min (units x) (units y) := by
  rw [units,Int.cast_min,← min_div_div_right (by norm_num : (0:ℚ)≤60)];rfl
theorem units_max (x y : ℤ) : units (max x y)=max (units x) (units y) := by
  rw [units,Int.cast_max,← max_div_div_right (by norm_num : (0:ℚ)≤60)];rfl
@[simp] theorem units_nat (x : ℕ) : units x=fix x := by simp [units,fix]
@[simp] theorem units_zero : units 0=0 := by simp [units]
theorem units_mul (n : ℕ) (x : ℤ) : units ((n:ℤ)*x)=n*units x := by
  rw [units,Int.cast_mul,Int.cast_natCast,mul_div_assoc];rfl

theorem convert_layers (k : ℕ) (a b c : ℤ) :
    units (layers k a b c) = loss k (units a) (units b) (units c) := by
  unfold layers loss
  split_ifs <;> simp only [units_min,units_zero,units_add,show units (2*a)=2*units a by
    unfold units;push_cast;ring]

def Fixed.agrees (f : Fixed) (p : ℕ) : Region → Prop
  | .flat s t a b c =>
    f.kind=.flat ∧ fix f.s=s ∧ fix f.t=t ∧ fix f.content=c ∧
    units f.a= -a ∧ units f.b= -b ∧ 0≤a ∧ 2*a≤b ∧
    0<t ∧ t≤step p ∧ step p≤p*t ∧ step p≤p*(step p-t) ∧ step p≤p*((p:ℚ)-1)*t ∧ s≤1
  | .pole s a b c =>
    f.kind=.pole ∧ fix f.s≤s ∧ fix f.content=c ∧ units f.a ≤ s-a ∧ units f.b≤s-b
  | .absent r =>
    f.kind=.unit r ∧ f.content=0 ∧ units f.a= -step p ∧ units f.b= -(2*step p)
  | _ => False

instance agreeDec (f : Fixed) (p : ℕ) (g : Region) : Decidable (f.agrees p g) := by
  cases g <;> unfold Fixed.agrees <;> infer_instance

def Fixed.Fits (f : Fixed) (p : ℕ) (g : Region) :=
  special p ∧ f.p=p ∧ fix f.d=step p ∧ f.agrees p g

instance fitsDec (f : Fixed) (p : ℕ) (g : Region) : Decidable (f.Fits p g) := by
  unfold Fixed.Fits special;infer_instance

theorem Fixed.content_eq {f : Fixed} {p : ℕ} {g : Region} (h : f.Fits p g) :
    fix f.content=g.content := by
  have a := h.2.2.2
  cases g
  · contradiction
  · exact a.2.2.2.1
  · exact a.2.2.1
  · simp [a.2.1,fix,Region.content]

def unitCost (f : Fixed) (b : Band) (m : Method) :=
  estimate f b m - (b.k:ℤ)*(12*b.i+b.j)*f.content

theorem cost_eq {f : Fixed} {p : ℕ} {g : Region} (h : f.Fits p g) (b : Band) (m : Method) :
    (estimate f b m:ℚ)/60 = (b.k:ℚ)*scaleOrder g b.toStrip + units (unitCost f b m) := by
  rw [unitCost,units,scaleOrder,← Fixed.content_eq h]
  simp only [Band.toStrip,fix]
  push_cast;ring

theorem method_free {f : Fixed} {b : Band} {m : Method} (h : f.kind≠.flat) :
    units (unitCost f b m)=
      units (match m with
        | .plain => layers b.k f.a f.b 0
        | .axis xs v => poleDepth f b.j xs + layers b.k f.a f.b (if v=0 then 0 else f.d)
        | .pair .. => boostPair f b 1
        | .doublePair .. => boostPair f b 2
        | .single _ => layers b.k f.a f.b 0 + f.t
        | .chain .. => layers b.k f.a f.b 0 + f.d
        | .unit _ => layers b.k f.a f.b 0 + (60/f.p:ℕ)) := by
  cases m <;> simp [unitCost,estimate,h]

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


theorem early_depth (sp : special p) (hd : d∈B.all) (a : oneLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200)
    (c : column O B true inv x z 0 X Y)
    (v : W.V.ν (x-1)=T) (ht : 0<T) :
    let j := useLag p d.j sg u
    W.prior (d.label sg) j ∧ O.lift.view.At T (O.low j X) ∧
    ∀ r : ℚ, O.lift.view.At r (O.low j X) → O.lift.view.At (r-T) (O.low j Y) := by
  simp only [oneLow,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨pre,k⟩ := access sp hd a.1 lo hi c
  rw [a.2] at k
  obtain ⟨g,j⟩ := at_root (b:=((sg ^^ inv) ^^ !(same p d.j u))) sp (range_y a.1) v ht
  refine ⟨pre,?_,?_⟩
  · simpa only [zero_div,sub_zero] using k.left_unit pre le_rfl j.ge g
  · intro r b
    have t := (show O.lift.view.At 0 _ from
      (O.lift.view.unit ((O.lift.evaluated _).trans g)).ge)
    have t' := b.left t
    exact PrimeVal.unit_zero (A:=Split.arrow O.lift.eval
      (splitRow true ((sg ^^ inv) ^^ !(same p d.j u)) (y u) 0 x)) k.noShift
      ((O.lift.evaluated _).trans j) t'

theorem one_depth (sp : special p) (hd : d∈B.all) (a : oneLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200)
    (c : column O B true inv x z 0 X Y)
    (v : W.V.ν (x-1)=T) (ht : 0<T) (hs : T≤step p) : P.At T X := by
  obtain ⟨prior,g,_⟩ := early_depth sp hd a lo hi c v ht
  have h : (1:ℚ)≤(useLag p d.j sg u).power p :=
    by exact_mod_cast Lag.pos W.V.prime (useLag p d.j sg u)
  exact (Cover.prior_eval O prior X g).weaken (le_min hs (by nlinarith))

theorem chain (sp : special p) (hd : d∈B.all) {u' : ℕ}
    (a : oneLow (second B) p d.j l h u) (b : oneLow (second B) p d.j l h u')
    (pos : 0<ord u') (early : ord u'<ord u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200)
    (c : column O B true inv x z 0 X Y)
    (v : W.V.ν (x-1)=T) (ht : 0<T)
    (h0 : step p≤p*T) (h1 : step p≤p*(step p-T)) (h2 : step p≤p*((p:ℚ)-1)*T) :
    P.At (step p) X ∧ P.At (step p) Y := by
  obtain ⟨prior,g,_⟩ := early_depth sp hd a lo hi c v ht
  obtain ⟨pr,g',k⟩ := early_depth sp hd b lo hi c v ht
  have s := p_le_q W.V.prime pos
  have qp : 0<(q p u':ℚ) := (show (0:ℚ)<p by exact_mod_cast W.V.pos).trans_le s
  have d' := (ram_spec W.V.prime).2.2.1
  have m := intermediate prior pr (X:=X) early g ht.le
  rw [lag_power,lag_power] at m
  have u₀ : (p:ℚ)*T ≤ q p u*T/q p u' := by
    rw [le_div_iff₀ qp]
    linarith only [mul_le_mul_of_nonneg_right (relative W.V.prime early) ht.le]
  have n := k _ (m.weaken (min_le_min_left _ u₀))
  constructor
  · exact (Cover.prior_eval O pr X g').weaken
      (le_min le_rfl (h0.trans (mul_le_mul_of_nonneg_right s ht.le)))
  · apply (Cover.prior_eval O pr Y n).weaken
    refine le_min le_rfl ?_
    rw [lag_power]
    have m₀ : step p ≤ (p:ℚ)*(min (step p) (p*T)-T) := by
      rcases le_total (step p) (p*T) with q|q
      · rw [min_eq_left q];exact h1
      · rw [min_eq_right q];linarith only [h2]
    exact m₀.trans (mul_le_mul_of_nonneg_right s
      (nonneg_of_mul_nonneg_right (d'.le.trans m₀) (by exact_mod_cast W.V.pos)))

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Period Slot
variable {R K : Type} [CommRing R] [Field K] {P : Period.Slot R K} {y : R}
  {pre : R → R → Prop} {n : ℕ} {r : ℕ → ℚ} {a b α : ℚ}

theorem first_layers (hn : Period.Normal n) (f : P.Full)
    (g : P.Reads pre 1 y n r) (j : P.Jet y 0 a b)
    (ha : 0≤α) (d : P.Depth pre 1 y α) :
    r 0 + loss n a b α ≤ amount n r := by
  have m := g.bound hn f (q:=0) (by simp) (by simp) j ha d (by simp : (0:ℚ)+r 0≤r 0)
  simpa using m

theorem first_depth (hn : Period.Normal n) (f : P.Full)
    (g : P.Reads pre 1 y n r) (j : P.Jet y 0 a b) :
    r 0 + loss n a b 0 ≤ amount n r := first_layers hn f g j le_rfl (P.depth_zero _ _ _)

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

open Slot
variable {r : ℕ → ℚ} {S A C k : ℚ} {f : Fixed}

theorem cold_layers (hd : d∈B.all) (v : W.V.ν (x-1)=T) (ht : 0<T)
    (j : O.lift.D x 0 A C) (a : 0≤A) (b : 2*A≤C)
    (read : alignedRead O B true inv x z 0 d r) :
    r 0+loss d.k (-A) (-C) 0 ≤ amount d.k r := by
  by_cases h : d.k=1
  · simp [h,amount,loss]
  obtain ⟨i,g⟩ := strip_primary hd h
  unfold alignedRead at read
  rw [i,g] at read
  have r' := read.primary v ht
  simp only [zero_div,neg_zero,P.Tzero,one_mul] at r'
  apply first_depth (strip_normal hd) O.lift.full r'
  have u := close_value v ht
  let b' := (d.label sg).2 ^^ inv
  have g' : O.lift.D (if b' then x⁻¹ else x) 0 A C := by
    split
    · simpa using j.inv (W.V.unit u) a b
    · exact j
  have k := g'.sub (O.lift.one.decay a (by linarith))
  exact k.jet.weaken le_rfl (by linarith) (by linarith)

theorem cold_first (hd : d∈B.all) (sp : special p)
    (top : W.V.ν (x^12-1)=S) (v : W.V.ν (x-1)=T) (ht : 0<T) (hs : S≤1)
    (read : alignedRead O B true inv x z 0 d r)
    {a : ℚ} (m : ∀ X Y : P.S, column O B true inv x z 0 X Y → P.At a X ∧ P.At a Y) :
    d.i*S + a ≤ r 0 := by
  obtain ⟨X,Y,c,u⟩ := read.free 0 (strip_normal hd).1
  have h := m ⟨X,u.1⟩ ⟨Y,u.2.1⟩ c
  obtain ⟨g,k⟩ := cold_content sp (Table.strip_listed _ hd) (sg ^^ inv)
    (close_value v ht) top.ge hs
  have b := u.first ((O.lift.at_iff.mpr g).mul h.1) ((O.lift.at_iff.mpr k).mul h.2)
  rwa [min_self] at b

theorem cold_one (sp : special p) (hd : d∈B.all) (a : oneLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200)
    (v : W.V.ν (x-1)=T) (ht : 0<T) (hs : T≤step p) (i : d.i=0)
    (read : alignedRead O B true inv x z 0 d r) : T ≤ r 0 := by
  obtain ⟨X,Y,c,g⟩ := read.free 0 (strip_normal hd).1
  have dX := one_depth (X:=⟨X,g.1⟩) (Y:=⟨Y,g.2.1⟩) sp hd a lo hi c v ht hs
  obtain ⟨h₁,h₂⟩ := at_root (b:=sg ^^ inv) sp (B.strip_name _ hd) v ht
  rw [← i] at h₁ h₂
  have q := g.first ((O.lift.at_iff.mpr (W.V.unit h₁).ge).mul dX)
    ((O.lift.at_iff.mpr h₂.ge).mul (Slot.integral_at g.2.1))
  simpa using q

theorem settle_flat {b : Band} (hp : f.Fits p (.flat S T A C k))
    (hd : b.toStrip∈B.all) {m : Method} (a : ready (second B) f b l h m)
    (hz : (l:ℚ)/200 ≤ z) (hl : z < h/200) :
    Admits B p (.flat S T A C k) 0 b.toStrip z (estimate f b m/60) := by
  intro sg E _ _ _ t τ e v W R K _ _ P O inv x norm r rd
  rw [mul_zero,zero_div] at rd
  change alignedRead O B true inv x z 0 b.toStrip r at rd
  rw [cost_eq hp]
  apply add_le_add le_rfl
  obtain ⟨sp,base,d',h⟩ := hp
  obtain ⟨kind,s',t',c',a',b',ha,hb,v0,v1,m1,m2,m3,s1⟩ := h
  simp only [Region.holds,div_one] at norm
  obtain ⟨t,va,j⟩ := norm
  have b₀ := cold_layers hd va v0 (j O.lift (period_base O)) ha hb rd
  have cost (u : ℤ) : units ((b.i:ℤ)*f.s+u)=(b.i:ℚ)*S+units u := by
    rw [units_add,units_mul,units_nat,s']
  cases m with
  | plain =>
    have h₁ := cold_first hd sp t va v0 s1 rd (a:=0)
      (fun X Y _ => ⟨integral_at X.property,integral_at Y.property⟩)
    simp only [unitCost,estimate,kind,BEq.rfl,ite_true,add_assoc,add_sub_cancel_left]
    rw [cost,convert_layers,a',b',units_zero]
    rw [add_zero] at h₁
    exact le_trans (add_le_add h₁ le_rfl) b₀
  | single u =>
    simp only [ready,kind,base,BEq.rfl,Bool.and_eq_true,beq_iff_eq,true_and] at a
    have g := cold_one sp hd a.2 hz hl va v0 v1 a.1 rd
    simp only [unitCost,estimate,kind,BEq.rfl,ite_true,add_assoc,add_sub_cancel_left]
    rw [cost,a.1,Nat.cast_zero,zero_mul,zero_add,units_add,convert_layers,
      a',b',units_zero,units_nat,t',add_comm]
    exact (add_le_add g le_rfl).trans b₀
  | chain u w =>
    simp only [ready,kind,base,BEq.rfl,Bool.and_eq_true,decide_eq_true_eq,true_and] at a
    obtain ⟨⟨l₁,l₂⟩,e₁,e₂⟩ := a
    have g := cold_first hd sp t va v0 s1 rd
      (fun X Y c => chain (X:=X) (Y:=Y) sp hd l₁ l₂ e₁ e₂ hz hl c va v0 m1 m2 m3)
    simp only [unitCost,estimate,kind,BEq.rfl,ite_true,add_assoc,add_sub_cancel_left]
    rw [cost,units_add,convert_layers,a',b',units_zero,units_nat,d',add_comm _ (step p),← add_assoc]
    exact (add_le_add g le_rfl).trans b₀
  | _ => simp [ready,kind] at a

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open PrimeVal
noncomputable section
variable {E : Type} [Field E] {p j i r u : ℕ} {x : E} {V : PrimeVal E p} {d : ℚ}

theorem reversed (sp : special p) (h : Table.listed j i) (hx : V.ν x=0)
    (a : 0<d) (b : d≤1) :
    V.red d (Packet.eval x (Table.row j i).reverse) =
      (-1)^i*V.red d (Packet.eval x (Table.row j i)) := by
  have n := V.nz (V.unit hx)
  have u : V.At 0 x := (V.unit hx).ge
  have v : V.At 0 x⁻¹ := by simpa [At] using (V.inv (V.unit hx)).ge
  have q := V.red_mul d v u
  rw [inv_mul_cancel₀ n,V.red_one] at q
  have eq : (V.red d x⁻¹-1)*V.red d x=(-1)*(V.red d x-1) := by
    rw [sub_mul,← q];ring
  rw [backward_eval h n,V.red_mul d (V.red_packet d v _).1 (u.pow0 i),
     red_eval sp h v a b,red_eval sp h u a b,V.red_pow d u,
     mul_assoc,← mul_pow,eq,mul_pow]
  ring

theorem residue_flags (sp : special p) (h : Table.listed j i) (hx : V.ν x=0)
    (a : 0<d) (b : d≤1) :
    ∃ c : V.residue d,
      V.red d (pair j i x).1=V.red d x^j*c ∧
      V.red d (pair j i x).2=(-1)^i*c := by
  have m : V.At 0 x := (V.unit hx).ge
  refine ⟨V.red d (Packet.eval (x^12) (Table.row j i)),?_,?_⟩
  · rw [pair,Packet.lead]
    dsimp only
    rw [V.red_mul d (m.pow0 _) (V.red_packet d (m.pow0 _) _).1,V.red_pow d m]
  · exact reversed sp h (by rw [V.ν.map_pow,hx,nsmul_zero]) a b

theorem order_relation (sp : special p) (hx : V.ν x=0)
    (h : ResidueOrder V x r) :
    let z := V.red (1/p) x
    z^(mod p*r)=1 ∧ (r%2=0 → z^(mod p*(r/2))= -1) := by
  have m : V.At 0 x := (V.unit hx).ge
  rw [ResidueOrder,same_mod sp] at h
  dsimp only
  constructor
  · have g := (V.red_eq ((m.pow0 _).pow0 _) V.at_one).mpr h.1
    rwa [V.red_pow _ (m.pow0 _),V.red_pow _ m,← pow_mul,V.red_one] at g
  intro even
  have v := (V.red_zero_iff (((m.pow0 _).pow0 _).add V.at_one)).mpr (h.2.1 even)
  rw [V.red_add _ ((m.pow0 _).pow0 _) V.at_one,V.red_pow _ (m.pow0 _),V.red_pow _ m,
    ← pow_mul,V.red_one] at v
  exact eq_neg_of_add_eq_zero_left v

theorem order_accord {R : Type} [CommRing R] {z : R}
    (e : z^(mod p*r)=1 ∧ (r%2=0 → z^(mod p*(r/2))= -1))
    (h : sameUnit p j i r u) :
    if same p j u then z^j=(-1)^i*(z^y u)^(q p u)
    else z^j*(z^y u)^(q p u)=(-1)^i := by
  let a := if same p j u then j else j+q p u*y u
  let b := if same p j u then q p u*y u else 0
  have eq : z^a=(-1)^i*z^b := by
    by_cases c : i%2=0
    · have m : a ≡ b [MOD mod p*r] := by
        rw [sameUnit] at h
        exact eq_of_beq (by simpa only [ite_eq_left c] using h)
      rw [(Nat.even_iff.mpr c).neg_one_pow,one_mul];exact pow_eq_pow_of_modEq m e.1
    have g : r%2=0 ∧ a ≡ b+mod p*(r/2) [MOD mod p*r] := by
      simpa only [sameUnit,ite_eq_right c,Bool.and_eq_true,beq_iff_eq,a,b,Nat.ModEq] using h
    rw [pow_eq_pow_of_modEq g.2 e.1,pow_add,e.2 g.1,
      (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp c)).neg_one_pow,mul_comm _ (-1:R)]
  unfold a b at eq
  split at eq
  next h => rw [ite_eq_left h,pow_right_comm,← pow_mul];exact eq
  next h => rw [ite_eq_right h,pow_right_comm,← pow_mul,← pow_add];simpa using eq

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open PrimeVal
variable {E : Type} [Field E] {p j i r u : ℕ} {V : PrimeVal E p}
   {x : E}

theorem range_q (sp : special p) : (0:ℚ)<1/p ∧ (1:ℚ)/p≤step p ∧ (1:ℚ)/p≤1 ∧
    (60/p:ℕ) / (60:ℚ)=1/p := by
  rcases sp with rfl|rfl <;> norm_num [step,ram]

theorem unit_transfer (sp : special p) (hx : V.ν x=0)
    (h : ResidueOrder V x r) (hj : Table.listed j i) (e : sameUnit p j i r u) (rev : Bool) (n : y u ∈ names) :
    V.multiple (1/p) (q p u) (splitRow false rev j i x)
      (splitRow false (rev ^^ !(same p j u)) (y u) 0 x) := by
  have a := order_accord (order_relation sp hx h) e
  obtain ⟨f,g⟩ := range_q sp
  obtain ⟨c,v,w⟩ := residue_flags sp hj hx f g.2.1
  have l : Table.row (y u) 0=[1] := by
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with a|a <;> rw [a] <;> rfl
  have m : pair (y u) 0 x = (x^y u,1) := by
    simp [pair,l,Packet.lead,Packet.trail,Packet.eval]
  by_cases b : same p j u
  · rw [ite_eq_left b] at a
    refine ⟨(-1)^i*c,?_⟩
    cases rev <;> simp only [splitRow,turn,Bool.false_eq_true,ite_false,ite_true,b,
      Bool.not_true,Bool.xor_false,Prod.fst_swap,Prod.snd_swap,m,V.red_one,one_pow,
      V.red_pow _ (V.unit hx).ge,v,w,a] <;> constructor <;> ring
  rw [ite_eq_right b] at a
  refine ⟨V.red (1/p) x^j*c,?_⟩
  have b0 : same p j u=false := Bool.eq_false_iff.mpr b
  cases rev <;> simp only [splitRow,turn,Bool.false_eq_true,ite_false,ite_true,b0,
    Bool.not_false,Bool.xor_true,Bool.not_true,Prod.fst_swap,Prod.snd_swap,m,V.red_one,one_pow,
    V.red_pow _ (V.unit hx).ge,v,w] <;> constructor <;> first | ring1 | rw [← a];ring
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

open Slot
variable {f : Fixed} {r : ℕ → ℚ} {o : ℕ}

theorem unit_low (sp : special p) (hd : d∈B.all) (a : oneLow (second B) p d.j l h u)
    (sameU : sameUnit p d.j d.i o u) (hx : W.V.ν x=0) (orbit : ResidueOrder W.V x o)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200)
    (c : column O B false inv x z 0 X Y) :
    let A := splitRow false (sg ^^ inv) d.j d.i x
    P.At (1/p) (O.lift.ι A.1*X+O.lift.ι A.2*Y) := by
  simp only [oneLow,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨pre,g⟩ := access sp hd a.1 lo hi c
  rw [a.2] at g
  have u₀ : O.lift.view.ν (O.lift.eval x)=0 := (O.lift.evaluated _).trans hx
  have l : ResidueOrder O.lift.view (O.lift.eval x) o := by
    refine ⟨?_,?_,orbit.2.2⟩
    · have w := O.lift.at_eval.mpr orbit.1
      rwa [map_sub,map_pow,map_pow,map_one] at w
    · intro even
      have w := O.lift.at_eval.mpr (orbit.2.1 even)
      rwa [map_add,map_pow,map_pow,map_one] at w
  let A := splitRow false (sg ^^ inv) d.j d.i x
  let C := splitRow false ((sg ^^ inv) ^^ !(same p d.j u)) (y u) 0 x
  have m : O.lift.view.multiple (1/p) (p^ord u) (Split.arrow O.lift.eval A)
      (Split.arrow O.lift.eval C) := by
    unfold A C
    rw [Split.row_map,Split.row_map]
    exact unit_transfer sp u₀ l (Table.strip_listed _ hd) sameU _ (range_y a.1)
  have hA : O.lift.view.regular (Split.arrow O.lift.eval A) := by
    unfold A;rw [Split.row_map];exact PrimeVal.regular_pair (O.lift.view.unit u₀).ge _ _ _ _
  have hC : O.lift.view.regular (Split.arrow O.lift.eval C) := by
    unfold C;rw [Split.row_map];exact PrimeVal.regular_pair (O.lift.view.unit u₀).ge _ _ _ _
  obtain ⟨pos,b,b',_⟩ := range_q sp
  have u := m.zero pos b' hA hC (O.low_at pre X) (O.low_at pre Y)
    (O.high_at X) (O.high_at Y) ((Cover.power_reduction O pre X).weaken b)
    ((Cover.power_reduction O pre Y).weaken b) g.noShift
  dsimp only
  rw [Slot.At,Slot.ord,map_add,map_mul,map_mul]
  exact u

theorem plain_layers (hd : d∈B.all) {a b : ℚ} (j : P.Jet (O.lift.ι x) 0 a b)
    (read : alignedRead O B false inv x z 0 d r) :
    r 0+loss d.k a b 0 ≤ amount d.k r := by
  by_cases h : d.k=1
  · simp [h,loss,amount]
  obtain ⟨i,g⟩ := strip_primary hd h
  unfold alignedRead at read
  rw [g,i] at read
  exact first_depth (strip_normal hd) O.lift.full read.free_primary j

theorem settle_unit {b : Band} (hp : f.Fits p (.absent o))
    (hd : b.toStrip∈B.all) {m : Method} (a : ready (second B) f b l h m)
    (hz : (l:ℚ)/200 ≤ z) (hl : z < h/200) :
    Admits B p (.absent o) 0 b.toStrip z (estimate f b m/60) := by
  intro sg E _ _ _ t τ e v W R K _ _ P O inv x norm r rd
  rw [mul_zero,zero_div] at rd
  change alignedRead O B false inv x z 0 b.toStrip r at rd
  rw [cost_eq hp]
  apply add_le_add le_rfl
  obtain ⟨sp,base,d',h⟩ := hp
  obtain ⟨kind,_,a',b'⟩ := h
  have nf : f.kind ≠ .flat := by simp [kind]
  obtain ⟨x0,_,n⟩ := norm
  have sm : ¬5 ≤ p := by rcases sp with rfl|rfl <;> decide
  rw [ite_eq_right sm] at n
  obtain ⟨orb,j⟩ := n
  have jet := (j O.lift (period_base O)).jet
  rw [zero_sub,zero_sub,← a',← b'] at jet
  have t := plain_layers hd jet rd
  have reg := PrimeVal.regular_pair (W.V.unit x0).ge false (sg ^^ inv) b.j b.i
  rw [method_free nf]
  cases m with
  | plain =>
    have first := rd.free.first (strip_normal hd).1 (O.lift.at_iff.mpr reg.1)
      (O.lift.at_iff.mpr reg.2)
    rw [min_self] at first
    simp only [convert_layers,units_zero]
    exact (le_add_of_nonneg_left first).trans t
  | unit u =>
    simp only [ready,base,kind,Bool.and_eq_true] at a
    obtain ⟨X,Y,c,q₁,q₂,A,e₁,e₂⟩ := rd.free 0 (strip_normal hd).1
    have m := unit_low (X:=⟨X,q₁⟩) (Y:=⟨Y,q₂⟩) sp hd a.1 a.2 x0 orb hz hl c
    rw [pow_zero,one_mul] at e₁
    have f₁ := m.le ((congrArg P.ord e₁).trans e₂)
    have e : fix (60/p)=1/(p:ℚ) := (range_q sp).2.2.2
    simp only [units_add,convert_layers,units_zero,units_nat,base,e]
    rw [add_comm];exact (add_le_add f₁ le_rfl).trans t
  | _ => simp [ready,kind] at a

end
end ABC3.Twelve.FiniteCost

