import ABC3.TwelveLayers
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
variable {r : ℕ → ℚ}

def polar (O : W.Orbit (e.localPi p) (d.label sg) P) (B : Profile)
    (inv : Bool) (x : E) (z : ℚ) : R → R → Prop :=
  if sg ^^ inv then column O B false inv x z 0
  else opposite (column O B false inv x z 0)

theorem polar_read (read : alignedRead O B false inv x z 0 d r) :
    P.Reads (polar O B inv x z) (O.lift.ι (pair d.j d.i x).2)
      (O.lift.ι (pair d.j d.i x).1) d.k r := by
  have a := read.free
  change P.Reads (column O B false inv x z 0)
    (O.lift.ι (turn (sg ^^ inv) (pair d.j d.i x)).1)
    (O.lift.ι (turn (sg ^^ inv) (pair d.j d.i x)).2) d.k r at a
  unfold turn at a
  rw [polar]
  split
  next q => rw [ite_eq_left q] at a;exact a
  next q => rw [ite_eq_right q] at a;exact a.symm

theorem polar_primary (hd : d∈B.all) (hk : d.k≠1)
    (read : alignedRead O B false inv x z 0 d r) :
    P.Reads (polar O B inv x z) 1 (O.lift.ι x) d.k r := by
  obtain ⟨i,j⟩ := strip_primary hd hk
  have a := polar_read read
  rw [i,j,primary_pair] at a
  simpa using a

theorem listed_low (a : openLow (second B) p d.j l h u) :
    Table.listed (y u) (aux u) := by
  have g := range_y a
  have c := (of_decide_eq_true (Bool.and_eq_true_iff.mp a).2).1
  rw [maximum B g] at c
  refine ⟨g,c.trans ?_⟩
  obtain ⟨j,e⟩ : ∃ j, y u=j ∧ j∈names := ⟨_,rfl,range_y a⟩
  rw [e.1]
  have h := e.2
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> cases B <;> decide

def useLeft (O : W.Orbit (e.localPi p) (d.label sg) P) (sp : special p)
    (hd : d∈B.all) (a : plusLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200) (v : W.V.ν x=T) (ht : 0<T) (inv : Bool) :
    Axis O (polar O B inv x z) (useLag p d.j sg u) (y u*T) := by
  obtain ⟨low,sign⟩ := Bool.and_eq_true_iff.mp a
  have list := listed_low low
  obtain ⟨va,vb⟩ := at_pole sp list v ht
  have J := linked W sp hd (Bool.and_eq_true_iff.mp low).1 sg
  have positive := mul_pos (show (0:ℚ)<y u by exact_mod_cast (Table.range list).1) ht
  refine Axis.ofEq J ((O.lift.evaluated _).trans vb) ((O.lift.evaluated _).trans va) positive ?_
  intro X Y c
  unfold polar at c
  split at c
  next yes =>
    have g := (access (X:=X) (Y:=Y) sp hd low lo hi c).2.noShift
    rw [sign,yes] at g
    exact g
  next no =>
    have g := (access (X:=Y) (Y:=X) sp hd low lo hi c).2.noShift
    rw [sign,Bool.eq_false_iff.mpr no,add_comm] at g
    exact g

def useRight (O : W.Orbit (e.localPi p) (d.label sg) P) (sp : special p)
    (hd : d∈B.all) (a : minusLow (second B) p d.j l h u)
    (lo : (l:ℚ)/200 ≤ z) (hi : z < h/200) (v : W.V.ν x=T) (ht : 0<T) (inv : Bool) :
    Axis O (opposite (polar O B inv x z)) (useLag p d.j sg u) (y u*T) := by
  obtain ⟨low,sign⟩ := Bool.and_eq_true_iff.mp a
  have list := listed_low low
  obtain ⟨va,vb⟩ := at_pole sp list v ht
  have J := linked W sp hd (Bool.and_eq_true_iff.mp low).1 sg
  have positive := mul_pos (show (0:ℚ)<y u by exact_mod_cast (Table.range list).1) ht
  refine Axis.ofEq J ((O.lift.evaluated _).trans vb) ((O.lift.evaluated _).trans va) positive ?_
  intro X Y c
  unfold opposite polar at c
  split at c
  next yes =>
    have g := (access (X:=Y) (Y:=X) sp hd low lo hi c).2.noShift
    rw [sign,yes,add_comm] at g
    exact g
  next no =>
    have g := (access (X:=X) (Y:=Y) sp hd low lo hi c).2.noShift
    rw [sign,Bool.eq_false_iff.mpr no] at g
    exact g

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

open Slot

namespace Proof
theorem open_unique {a b : ℕ} (_hd : d∈B.all) (h₀ : l<h)
    (g : openLow (second B) p d.j l h a) (k : openLow (second B) p d.j l h b)
    (eq : loc a=loc b) : aux a≤aux b := by
  have m := range_y g
  have y₀ : 0<y a := (Table.range (show Table.listed (y a) 0 from ⟨m,Nat.zero_le _⟩)).1
  have lo := (of_decide_eq_true (Bool.and_eq_true_iff.mp g).2).2.1
  have hi := (of_decide_eq_true (Bool.and_eq_true_iff.mp k).2).2.2
  have e : q p a=q p b := by rw [q,q,eq]
  rw [e] at lo
  have w := Nat.lt_of_mul_lt_mul_left (lo.trans_lt (h₀.trans_le hi))
  have L : 2400*aux a≤baseLow (second B) a := by unfold baseLow;omega
  have U : baseHigh (second B) b≤2400*(aux b+1) := by unfold baseHigh;omega
  omega

theorem token_eq {a b : ℕ} (hd : d∈B.all) (h₀ : l<h)
    (g : openLow (second B) p d.j l h a) (k : openLow (second B) p d.j l h b)
    (eq : useLag p d.j sg a=useLag p d.j sg b) : a=b := by
  have m := token_injective (names_of (Bool.and_eq_true_iff.mp g).1)
    (names_of (Bool.and_eq_true_iff.mp k).1) eq
  have j := le_antisymm (open_unique hd h₀ g k m) (open_unique hd h₀ k g m.symm)
  unfold loc at m
  unfold aux at j
  omega

end Proof

variable {f : Fixed} {xs : List ℕ} {r : ℕ → ℚ}

theorem pole_limit (f : Fixed) (j : ℕ) (xs : List ℕ) :
    units (poleDepth f j xs) ≤ j*fix f.s := by
  unfold poleDepth
  rw [units_max,units_zero]
  apply max_le (mul_nonneg (by positivity) (fix_nn _))
  rw [units_min,units_mul,units_nat]
  exact min_le_left _ _

theorem pole_axis (sp : special p) (hp : f.p=p) (hd : d∈B.all) (h₀ : l<h)
    (lo : (l:ℚ)/200≤z) (hi : z<h/200)
    (s0 : 0<T) (v : W.V.ν x=T) (s1 : fix f.s≤T) (d0 : fix f.d=step p)
    (a : xs.Nodup) (e₀ : ∀ u∈xs, plusLow (second B) p d.j l h u)
    (c : polar O B inv x z X Y) : P.At (units (poleDepth f d.j xs)) X := by
  let t := units (poleDepth f d.j xs)
  by_cases neg : t≤0
  · exact (integral_at X.property).weaken neg
  have w (u) (hu : u∈xs) := useLeft O sp hd (e₀ u hu) lo hi v s0 inv
  have open_ u hu := (Bool.and_eq_true_iff.mp (e₀ u hu)).1
  have q := least_le ((xs.length:ℤ)*f.d)
    (fun u => (FiniteCost.q f.p u:ℤ)*((y u:ℤ)*f.s-((xs.length-1:ℕ):ℤ)*gap f.p)) xs
  unfold t poleDepth at neg
  rw [units_max,units_zero] at neg
  rw [max_le_iff] at neg
  have g := le_of_not_ge (mt (And.intro (le_refl (0:ℚ))) neg)
  unfold poleDepth
  rw [units_max,units_zero,max_eq_right g]
  refine collect (O:=O) (J:=useLag p d.j sg) a (fun u hu v hv => Proof.token_eq hd h₀
    (open_ u hu) (open_ v hv)) (fun u hu => (w u hu).valid) ?_ ?_
  · rw [units_min]
    refine (min_le_right _ _).trans ?_
    have d : ∀ x y : ℤ, x≤y → units x≤units y := by
      intro x y l;unfold units;gcongr
    have b := d _ _ q.1
    rwa [units_mul,units_nat,d0] at b
  intro u hu
  apply ((w u hu).depth c).weaken
  have sq := q.2 u hu
  have q0 : (0:ℚ)<FiniteCost.q p u := by exact_mod_cast pow_pos W.V.pos (ord u)
  rw [lag_power,← le_sub_iff_add_le,div_le_iff₀ q0,units_min]
  apply (min_le_right _ _).trans
  have le {a b : ℤ} (r : a≤b) : units a≤units b := by unfold units;gcongr
  apply (le sq).trans
  rw [units_mul, hp]
  have eq (a b : ℤ) : units (a-b)=units a-units b := by simp [units,sub_div]
  rw [eq,units_mul,units_mul,units_nat,units_nat,contact_eq sp,mul_comm]
  gcongr

theorem polar_first (sp : special p) (hd : d∈B.all) (s0 : 0<T) (v : W.V.ν x=T)
    (read : alignedRead O B false inv x z 0 d r)
    {g : ℚ} (gl : g≤(d.j:ℚ)*T)
    (a : ∀ X Y : P.S, polar O B inv x z X Y → P.At g X) : g≤r 0 := by
  obtain ⟨X,Y,c,h⟩ := polar_read read 0 (strip_normal hd).1
  have xh := a ⟨X,h.1⟩ ⟨Y,h.2.1⟩ c
  obtain ⟨m,n⟩ := at_pole sp (Table.strip_listed _ hd) v s0
  have f := (O.lift.at_iff.mpr (W.V.unit n).ge).mul xh
  have j := (O.lift.at_iff.mpr m.ge).mul (integral_at h.2.1)
  rw [zero_add] at f;rw [add_zero] at j
  exact le_trans (le_min le_rfl gl) (h.first f j)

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

open Slot
variable {f : Fixed} {r : ℕ → ℚ}

theorem polar_min (hd : d∈B.all) {n : ℚ} (_s0 : 0<T) (_v : W.V.ν x=T)
    (read : alignedRead O B false inv x z 0 d r)
    (jet : P.Jet (O.lift.ι x) 0 (units f.a) (units f.b)) (n0 : 0≤n)
    (h : ∀ X Y : P.S, polar O B inv x z X Y → P.θ (X+O.lift.ι x*Y)=0 → P.At n Y) :
    r 0+loss d.k (units f.a) (units f.b) n ≤ amount d.k r := by
  by_cases k : d.k=1
  · simp [loss,k,amount]
  apply first_layers (strip_normal hd) O.lift.full (polar_primary hd k read) jet n0
  intro X Y hx hy c e
  rw [one_mul] at e
  exact h ⟨X,hx⟩ ⟨Y,hy⟩ c e

theorem polar_col (sp : special p) (hp : f.p=p) (hd : d∈B.all) (h₀ : l<h)
    (lo : (l:ℚ)/200≤z) (hi : z<h/200)
    (s0 : 0<T) (v : W.V.ν x=T) (s1 : fix f.s≤T) (d0 : fix f.d=step p)
    {xs : List ℕ} (a : xs.Nodup) (e₀ : ∀ u∈xs, plusLow (second B) p d.j l h u)
    (opp : u=0 ∨ minusLow (second B) p d.j l h u)
    (read : alignedRead O B false inv x z 0 d r)
    (jet : P.Jet (O.lift.ι x) 0 (units f.a) (units f.b)) :
    units (poleDepth f d.j xs + layers d.k f.a f.b (if u=0 then 0 else f.d)) ≤ amount d.k r := by
  have r0 := polar_first sp hd s0 v read
    ((pole_limit f d.j xs).trans (mul_le_mul_of_nonneg_left s1 (by positivity)))
    (fun X Y c => pole_axis (X:=X) (Y:=Y) sp hp hd h₀ lo hi s0 v s1 d0 a e₀ c)
  rw [units_add,convert_layers]
  apply (add_le_add r0 le_rfl).trans
  split
  next => rw [units_zero];exact plain_layers hd jet read
  next w =>
    let g := useRight O sp hd (opp.resolve_left w) lo hi v s0 inv
    rw [units_nat,d0]
    exact polar_min hd s0 v read jet (ram_spec W.V.prime).2.2.1.le
      (fun _ _ c h => g.meet c v s0 h)

theorem polar_pair (hd : d∈B.all) (s0 : 0<T) (v : W.V.ν x=T) (d0 : fix f.d=step p)
    (read : alignedRead O B false inv x z 0 d r)
    (jet : P.Jet (O.lift.ι x) 0 (units f.a) (units f.b))
    {u v' : Lag} {a b : ℚ}
    (left : Axis O (polar O B inv x z) u a)
    (right : Axis O (opposite (polar O B inv x z)) v' b) (n : ℕ)
    (deep : ∀ X Y : P.S, polar O B inv x z X Y →
       P.At (n*step p) X ∧ P.At (n*step p) Y) :
    units (boostPair f ⟨d.j,d.i,d.k,d.l,d.h⟩ n) ≤ amount d.k r := by
  obtain ⟨X,Y,c,h⟩ := polar_read read 0 (strip_normal hd).1
  obtain ⟨g,k⟩ := deep ⟨X,h.1⟩ ⟨Y,h.2.1⟩ c
  have vv := PrimeVal.regular_pair
    ((show W.V.At T x from v.ge).weaken s0.le) false false d.j d.i
  have hb := h.first ((O.lift.at_iff.mpr vv.2).mul g) ((O.lift.at_iff.mpr vv.1).mul k)
  rw [zero_add,min_self] at hb
  have h1 := polar_min hd s0 v read jet (ram_spec W.V.prime).2.2.1.le
    (fun _ _ d h => right.meet d v s0 h)
  have q : units ((n:ℤ)*f.d+layers d.k f.a f.b f.d) ≤ amount d.k r := by
    rw [units_add,units_mul,convert_layers,units_nat,d0]
    exact (add_le_add hb le_rfl).trans h1
  unfold boostPair
  dsimp only
  split
  next h =>
    rw [units_max,units_add,units_mul,convert_layers,units_nat,d0,units_add,units_mul,convert_layers,units_zero,units_nat,d0]
    rw [units_add,units_mul,convert_layers,units_nat,d0] at q
    refine max_le q (left.all_layers right (strip_primary hd (by omega)).2 (polar_primary hd (by omega) read) (strip_normal hd)
      v s0 jet ?_ ?_)
    · rw [← d0,units,fix]
      have a : (f.a:ℚ)≤ -(f.d:ℚ) := by exact_mod_cast h.2.1
      linarith only [a]
    · have a : (f.b:ℚ)≤ 2*(f.a:ℚ) := by exact_mod_cast h.2.2
      unfold units;linarith only [a]
  next => exact q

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

open Slot
variable {S A C k : ℚ} {f : Fixed} {g : Region}

theorem settle_pole {b : Band} (hp : f.Fits p (.pole S A C k))
    (hd : b.toStrip∈B.all) {m : Method} (a : ready (second B) f b l h m)
    (hz : (l:ℚ)/200 ≤ z) (hl : z < h/200) :
    Admits B p (.pole S A C k) 0 b.toStrip z (estimate f b m/60) := by
  intro sg E _ _ _ t τ e v W R K _ _ P O inv x norm r rd
  rw [mul_zero,zero_div] at rd
  change alignedRead O B false inv x z 0 b.toStrip r at rd
  rw [cost_eq hp]
  apply add_le_add le_rfl
  obtain ⟨sp,base,d',ag⟩ := hp
  obtain ⟨kind,s,_,a',b'⟩ := ag
  have nf : f.kind ≠ .flat := by simp [kind]
  have sn : 0≤S := le_trans (by unfold fix;positivity) s
  have ps : 0<f.s → 0<S := fun w => lt_of_lt_of_le (by unfold fix;positivity) s
  obtain ⟨x0,j⟩ := norm
  have jet := (j O.lift (period_base O)).jet.weaken sn a' b'
  rw [method_free nf]
  cases m with
  | plain =>
    have reg := PrimeVal.regular_pair ((show W.V.At S x from x0.ge).weaken sn) false (sg ^^ inv) b.j b.i
    have first := rd.free.first (strip_normal hd).1 (O.lift.at_iff.mpr reg.1)
      (O.lift.at_iff.mpr reg.2)
    rw [min_self] at first
    simp only [convert_layers,units_zero]
    exact (le_add_of_nonneg_left first).trans (plain_layers hd jet rd)
  | axis xs u =>
    simp [ready,base,kind] at a
    obtain ⟨⟨⟨s₀,nd⟩,ok⟩,op⟩ := a
    have lh : l<h := by exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0:ℚ)<200)).mp (hz.trans_lt hl)
    exact polar_col sp base hd lh hz hl (ps s₀) x0 s d' nd ok op rd jet
  | pair u v =>
    simp [ready,base,kind] at a
    obtain ⟨⟨s₀,L⟩,R⟩ := a
    let left := useLeft O sp hd L hz hl x0 (ps s₀) inv
    let right := useRight O sp hd R hz hl x0 (ps s₀) inv
    apply polar_pair hd (ps s₀) x0 d' rd jet left right 1
    intro X Y c
    rw [Nat.cast_one,one_mul]
    exact left.jointly right (X:=X) (Y:=Y) c
  | doublePair u v u' v' =>
    simp [ready,base,kind] at a
    obtain ⟨⟨⟨⟨⟨s₀,L⟩,R⟩,L'⟩,R'⟩,order⟩ := a
    let left := useLeft O sp hd L hz hl x0 (ps s₀) inv
    let right := useRight O sp hd R hz hl x0 (ps s₀) inv
    let left' := useLeft O sp hd L' hz hl x0 (ps s₀) inv
    let right' := useRight O sp hd R' hz hl x0 (ps s₀) inv
    apply polar_pair hd (ps s₀) x0 d' rd jet left right 2
    intro X Y c
    rw [Nat.cast_ofNat]
    exact left.pair_twice right left' right' (lt_min (max_lt order.1.1 order.1.2) (max_lt order.2.1 order.2.2)) (X:=X) (Y:=Y) c
  | _ => simp [ready,kind] at a

theorem Fixed.Fits.pays (hp : f.Fits p g) (B : Profile) : f.pays B p g := by
  intro b hd l h m a z _ hz hl
  cases g with
  | shifted => exact False.elim hp.2.2.2
  | flat => exact settle_flat hp hd a hz hl
  | pole => exact settle_pole hp hd a hz hl
  | absent => exact settle_unit hp hd a hz hl

end
end ABC3.Twelve.FiniteCost

