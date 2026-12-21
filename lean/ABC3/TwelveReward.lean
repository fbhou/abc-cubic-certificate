import ABC3.TwelveBasis
namespace ABC3.Twelve
open Period Slot NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sign b : Bool} {x : E} {z w s : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sign) P}
  {a : Voucher} {X Y : P.S}

namespace Voucher

theorem gate (hp : a.p=p) (h : a.permitted d.j d.i) (hd : d∈B.all) (hz : d.inside z)
    {flag : Bool} (col : column O B flag b x z w X Y) :
    W.prior (d.label sign) (a.lagOf sign) ∧
    O.gate (a.lagOf sign) w (splitRow flag ((sign ^^ b) ^^ a.swap) a.y a.r x) X Y := by
  subst p
  have h0 := earlier W h hd sign
  obtain ⟨l,hl,ins,r⟩ := uses h hd hz
  have j : rep (a.lagOf sign).label.1=a.y := rep_position h.2.2.2.2.2.1.1
  have v : ((a.lagOf sign).label.2 ^^ b)=((sign ^^ b) ^^ a.swap) := by
    unfold lagOf;dsimp;cases sign <;> cases b <;> cases a.swap <;> rfl
  have q := col X.property Y.property _ h0 l (by rwa [j]) ins
  rw [j,r,v] at q
  exact ⟨h0,q⟩

theorem data (O : W.Orbit (e.localPi p) (d.label sign) P)
    {flag : Bool} (b : Bool) (hx : W.V.At 0 x) (hp : a.p=p)
    (h : Packet.valid p a.q d.j d.i a.y a.r a.swap
      (Table.row d.j d.i) (Table.row a.y a.r)) :
    let A := Split.arrow O.lift.eval (splitRow flag b d.j d.i x)
    let U := Split.arrow O.lift.eval (splitRow flag (b ^^ a.swap) a.y a.r x)
    O.lift.view.regular A ∧ O.lift.view.regular U ∧ O.lift.view.multiple 1 (p^a.lag) A U := by
  dsimp only
  rw [Split.row_map,Split.row_map]
  have hx' := O.lift.at_eval.mpr hx
  refine ⟨PrimeVal.regular_pair hx' _ _ _ _,PrimeVal.regular_pair hx' _ _ _ _,?_⟩
  have g := PrimeVal.packet_multiple hx' hp h flag b
  have q : a.q=p^a.lag := by rw [Voucher.q,hp]
  rwa [q] at g

theorem reduction (hp : 5≤p) {u : Lag}
    (prior : W.prior (d.label sign) u) (X : P.S) :
    O.lift.view.At 1 (P.θ X-(O.low u X)^u.power p) := by
  have r := Cover.power_reduction O prior X
  rwa [(large_step hp).1] at r

theorem free (hx : W.V.At 0 x) (hp : a.p=p) (h : a.permitted d.j d.i)
    (b0 : Packet.valid p a.q d.j d.i a.y a.r a.swap
      (Table.row d.j d.i) (Table.row a.y a.r)) (hd : d∈B.all) (hz : d.inside z)
    (col : column O B false b x z 0 X Y) :
    let A := splitRow false (sign ^^ b) d.j d.i x
    P.At 1 (O.lift.ι A.1*X+O.lift.ι A.2*Y) := by
  obtain ⟨prior,g⟩ := gate hp h hd hz (X:=X) (Y:=Y) col
  obtain ⟨A,U,m⟩ := data O (flag:=false) (sign ^^ b) hx hp b0
  have h7 : 5≤p := hp ▸ h.1
  have u := m.zero (by norm_num) le_rfl A U (O.low_at prior X) (O.low_at prior Y)
    (O.high_at X) (O.high_at Y) (reduction h7 prior _) (reduction h7 prior _) g.noShift
  dsimp only
  rw [Slot.At,Slot.ord,map_add,map_mul,map_mul]
  exact u

theorem measured (hx : W.V.At 0 x) (hp : a.p=p) (h : a.permitted d.j d.i)
    (b0 : Packet.valid p a.q d.j d.i a.y a.r a.swap
      (Table.row d.j d.i) (Table.row a.y a.r)) (hd : d∈B.all) (hz : d.inside z)
    (col : column O B true b x z w X Y) (hw : 0≤w)
    (lo : W.V.At s (splitRow true ((sign ^^ b) ^^ a.swap) a.y a.r x).2) :
    let A := splitRow true (sign ^^ b) d.j d.i x
    P.At (min 1 (a.q*s-w)) (O.lift.ι A.1*X) := by
  obtain ⟨prior,g⟩ := gate hp h hd hz (X:=X) (Y:=Y) col
  obtain ⟨A,U,m⟩ := data O (flag:=true) (sign ^^ b) hx hp b0
  have h7 : 5≤p := hp ▸ h.1
  have u := m.raise A U (O.low_at prior X) (O.high_at X)
    (reduction h7 prior _) (g.left prior hw lo)
  have pos : 0<(↑(p^a.lag:ℕ):ℚ) := by positivity
  have e : (a.lagOf sign).power p=p^a.lag := rfl
  rw [e,mul_sub,mul_div_cancel₀ _ pos.ne'] at u
  dsimp only
  rw [Slot.At,Slot.ord,map_mul,show a.q=p^a.lag by rw [q,hp]]
  exact u

end Voucher
end
end ABC3.Twelve

namespace ABC3.Twelve
open Period
variable {E : Type} [Field E] {p j i : ℕ} {V : PrimeVal E p}
  {x : E} {s t : ℚ} {b : Bool}

theorem primary_pair (x : E) : pair 1 0 x=(x,1) := by
  change (Packet.lead 1 [1] x,Packet.trail [1] x)=(x,1)
  simp [Packet.lead,Packet.trail,Packet.eval]

theorem primary_flag (h : x≠0) (b : Bool) : splitRow true b 1 0 x =
    stretch (if b then x else 1) (1,(if b then x⁻¹ else x)-1) := by
  cases b <;> simp [splitRow,turn,primary_pair,stretch,mul_sub,h]

theorem primary_free (x : E) (b : Bool) : splitRow false b 1 0 x = turn b (x,1) := by
  simp [splitRow,primary_pair]

theorem measured_depth (h : Table.listed j i) (b : Bool) (hx : V.At t (x-1)) (ht : 0≤t) :
    V.At ((2*i+1:ℕ)*t) (splitRow true b j i x).2 := by
  have g := Packet.measure h hx ht
  cases b
  · exact g
  have f := g.neg
  rw [neg_sub] at f
  exact f

theorem measured_boost (h : Table.listed j i) (b : Bool) (hx : V.At t (x-1)) (ht : 1/2≤t)
    (a : Voucher) (hp : a.p=p) (ok : a.permitted j i)
    (packet : Packet.valid p a.q j i a.y a.r a.swap (Table.row j i) (Table.row a.y a.r)) :
    V.At ((2*i+1:ℕ)*t+1) (splitRow true b j i x).2 := by
  have g := Packet.bonus_measure h hx ht a hp ok packet
  cases b
  · exact g
  have f := g.neg
  rw [neg_sub] at f
  exact f

namespace Lift
variable {R K : Type} [CommRing R] [Field K] {P : Period.Slot R K}
  {L : Lift V P} {a c : ℚ}

theorem inverse_close (val : V.ν (x-1)=t) (ht : 0<t) :
    V.ν (x⁻¹-1)=t := by
  have u := V.unit (close_value val ht)
  change V.ν (x⁻¹-1)=_
  rw [← one_div,V.ratio_depth (by simpa using u),V.volte,val]

theorem D.inverse_close (h : L.D (x-1) t a c) (v : V.ν x=0) (ht : 0≤t)
    (ha : 0≤a) (hc : 2*a≤c) : L.D (x⁻¹-1) t a c := by
  have n := V.nz (V.unit v)
  have j : L.D x 0 a c := by
    have w := (h.weaken ht (a:=a) (d:=c) (by linarith) (by linarith)).add
      (L.one.decay ha (by linarith))
    rwa [sub_add_cancel] at w
  have k := h.neg.div j (V.unit v) ha hc
  rw [neg_sub,sub_div,div_self n,one_div,sub_zero] at k
  exact k

theorem D.oriented (h : L.D (x-1) t a c) (v : V.ν x=0) (ht : 0≤t)
    (ha : 0≤a) (hc : 2*a≤c) (b : Bool) : L.D ((if b then x⁻¹ else x)-1) t a c := by
  split
  · exact h.inverse_close v ht ha hc
  · exact h

theorem J.oriented (h : L.J x) (v : V.ν x=0) (b : Bool) : L.J (if b then x⁻¹ else x) := by
  split
  · exact h.inv v
  · exact h

end Lift
end ABC3.Twelve

namespace ABC3.Twelve
open Period Slot NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sign b : Bool} {x : E} {z w s : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sign) P}
  {a : Voucher} {X Y : P.S}


theorem first_free {r : ℕ → ℚ} (lead : d.k=1)
    (hx : W.V.At 0 x) (read : alignedRead O B false b x z 0 d r) :
    0 ≤ amount d.k r := by
  have v := PrimeVal.regular_pair hx false (sign ^^ b) d.j d.i
  have f := incoming.free read
  have e := f.first (by omega) (O.lift.at_iff.mpr v.1) (O.lift.at_iff.mpr v.2)
  rw [amount,ite_eq_left lead]
  exact (min_self _).symm.le.trans e

theorem reward_free {r : ℕ → ℚ} (hp : a.p=p) (h : a.permitted d.j d.i)
    (proof : Packet.valid p a.q d.j d.i a.y a.r a.swap (Table.row d.j d.i) (Table.row a.y a.r))
    (hd : d∈B.all) (hz : d.inside z) (hx : W.V.At 0 x)
    (read : alignedRead O B false b x z 0 d r) :
    1 ≤ amount d.k r := by
  have k := Voucher.single h hd
  rw [amount,ite_eq_left k]
  obtain ⟨u,y,c,hu,hy,A,e,g⟩ := (incoming.free read) 0 (by omega)
  rw [pow_zero,one_mul] at e
  have f := Voucher.free (O:=O) (X:=⟨u,hu⟩) (Y:=⟨y,hy⟩) hx hp h proof hd hz c
  apply f.le
  exact (congrArg P.ord e).trans g

theorem reward_measured {r : ℕ → ℚ} (hp : a.p=p) (h : a.permitted d.j d.i)
    (proof : Packet.valid p a.q d.j d.i a.y a.r a.swap (Table.row d.j d.i) (Table.row a.y a.r))
    (hd : d∈B.all) (hz : d.inside z) (hx : W.V.ν (x-1)=s) (hs : 1/2≤s) (hw : 0≤w)
    (read : alignedRead O B true b x z w d r) :
    min (w/2) ((2*d.i+1:ℕ)*s - w/2) + 1 ≤ amount d.k r := by
  have k := Voucher.single h hd
  rw [amount,ite_eq_left k]
  obtain ⟨u,y,c,e⟩ := read 0 (by omega)
  have hx0 := (W.V.unit (close_value hx (by linarith))).ge
  have g := measured_depth h.2.2.2.2.2.1 ((sign ^^ b) ^^ a.swap)
    (show W.V.At s (x-1) from hx.ge) (by linarith)
  have f := Voucher.measured (O:=O) (X:=⟨u,e.1⟩) (Y:=⟨y,e.2.1⟩) hx0 hp h proof hd hz c hw g
  let D := ((2*d.i+1:ℕ):ℚ)*s
  let T := ((2*a.r+1:ℕ):ℚ)*s
  have y1 := measured_boost (Table.strip_listed _ hd) (sign ^^ b)
    (show W.V.At s (x-1) from hx.ge) hs a hp h proof
  have h₁ := (P.fil_bracket (w/2)).atLeast.mul f
  have h₂ := (P.fil_bracket (-(w/2))).atLeast.mul
    ((O.lift.at_iff.mpr y1).mul (Slot.integral_at e.2.1))
  rw [← mul_assoc (P.T _)] at h₁ h₂
  apply le_trans _ (e.first h₁ h₂)
  have gap : ((2*d.i+1:ℕ):ℚ)+2≤(a.q:ℚ)*((2*a.r+1:ℕ):ℚ) := by
    have l := h.2.2.2.2.2.2.2.1
    exact_mod_cast (by omega : 2*d.i+1+2≤a.q*(2*a.r+1))
  have q : D+1≤a.q*T := by
    unfold D T
    nlinarith [mul_le_mul_of_nonneg_right gap (by linarith : 0≤s)]
  change min (w/2) (D-w/2)+1 ≤ min (w/2+min 1 (a.q*T-w)) (-(w/2)+(D+1+0))
  apply le_min
  · rw [← sub_le_iff_le_add',le_min_iff]
    constructor <;> linarith [min_le_left (w/2) (D-w/2),min_le_right (w/2) (D-w/2)]
  · linarith [min_le_right (w/2) (D-w/2)]

end
end ABC3.Twelve

namespace ABC3.Twelve
open Period Slot
variable {E R K : Type} [Field E] [CommRing R] [Field K]
  {p : ℕ} {V : PrimeVal E p} {P : Slot R K} {L : Lift V P}
  {d : Strip} {pre : R → R → Prop} {x : E}
  {t z w a c : ℚ} {b : Bool} {r : ℕ → ℚ}

theorem incoming.primary (h : incoming L pre w (splitRow true b 1 0 x) d.k r)
    (val : V.ν (x-1)=t) (ht : 0<t) :
    P.Reads pre (P.T (w/2))
      (P.T (-(w/2))*L.ι ((if b then x⁻¹ else x)-1)) d.k r := by
  have g := close_value val ht
  have f : V.ν (if b then x else 1)=((0:ℚ):WithTop ℚ) := by split <;> simp [g]
  rw [primary_flag (V.nz (V.unit g)) b] at h
  have u := h.unscale f
  simpa only [sub_zero,incoming,map_one,mul_one] using u

theorem orient_val (b : Bool) (v : V.ν (x-1)=t) (ht : 0<t) :
    V.ν ((if b then x⁻¹ else x)-1)=t := by split;exact Lift.inverse_close v ht;exact v

theorem incoming.free_primary (h : incoming L pre 0 (splitRow false b 1 0 x) d.k r) :
    P.Reads (fun X Y => if b then pre X Y else pre Y X) 1 (L.ι x) d.k r := by
  rw [primary_free] at h
  have q := h.free
  cases b
  · simpa only [turn,Bool.false_eq_true,ite_false,map_one] using q.symm
  · simpa only [turn,ite_true,Prod.fst_swap,Prod.snd_swap,map_one] using q

theorem incoming.shifted_ordinary (h : incoming L pre (z*t/6) (splitRow true b d.j d.i x) d.k r)
    (listed : Table.listed d.j d.i) (ord : Normal d.k)
    (multi : d.k≠1 → d.i=0 ∧ d.j=1)
    (val : V.ν (x-1)=t) (ht : 0<t) (hz : 0≤z)
    (j : L.D (x-1) t 1 2) (sh : t=1 → L.J x) :
    measured t d z ≤ (amount d.k r:ℝ) := by
  have unit := close_value val ht
  rw [mul_comm z t] at h
  by_cases h1 : d.k=1
  · have y := PrimeVal.regular_pair (V.unit unit).ge true b d.j d.i
    exact measured_single z t ht.le h1 h (L.at_iff.mpr y.1)
      (L.at_iff.mpr (measured_depth listed b val.ge ht.le))
  obtain ⟨hi,hj⟩ := multi h1
  rw [hj,hi] at h
  have m := j.oriented unit ht.le (by norm_num) (by norm_num) b
  apply measured_main L.full ord hi m.jet ((L.val _).trans (orient_val b val ht)) _
    (h.primary val ht) ht.le hz
  intro e
  subst t
  have a := ((sh rfl).oriented unit b).sub L.one
  exact Jet.split L.full a (L.at_iff.mpr (orient_val b val ht).ge) (by norm_num)

theorem incoming.pole_ordinary (h : incoming L pre 0 (splitRow false b d.j d.i x) d.k r)
    (ord : Normal d.k) (multi : d.k≠1 → d.i=0 ∧ d.j=1)
    (ht : 0≤t) (j : L.D x t 1 2) :
    Profile.silent t d ≤ (amount d.k r:ℝ) := by
  by_cases h1 : d.k=1
  · have y := PrimeVal.regular_pair (j.val.weaken ht) false b d.j d.i
    have q := h.free.first ord.1 (L.at_iff.mpr y.1) (L.at_iff.mpr y.2)
    rw [min_self] at q
    simpa [Profile.silent,amount,h1] using (Rat.cast_le (K:=ℝ)).mpr q
  obtain ⟨hi,hj⟩ := multi h1
  rw [hj,hi] at h
  exact Leg.zero_bound L.full ord ht h.free_primary (j.jet.weaken ht le_rfl le_rfl)

end ABC3.Twelve

namespace ABC3.Twelve
open Period Slot NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sign b : Bool} {x : E} {z w s : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sign) P}
  {a : Voucher} {X Y : P.S}

open scoped Classical

def Earns (p : ℕ) (d : Strip) : Prop :=
  ∃ a : Voucher, a.p=p ∧ a.permitted d.j d.i ∧ Packet.valid p a.q d.j d.i a.y a.r a.swap
    (Table.row d.j d.i) (Table.row a.y a.r)

def credit (d : Strip) (u : Prop) : ℝ := if u then d.k else 0

theorem period_base (O : W.Orbit (e.localPi p) (d.label sign) P) :
    O.lift.Base e.F.toSubfield :=
  e.base (fun x hx => O.coeff x (e.sub hx))

theorem measured_earned {r : ℕ → ℚ}
    (hd : d∈B.all) (hz : d.inside z) (hx : W.V.ν (x-1)=s) (hs : 1/2≤s)
    (a : Earns p d) (read : alignedRead O B true b x z (z*s/6) d r) :
    measured s d z + d.k ≤ (amount d.k r:ℝ) := by
  obtain ⟨a,hp,h,f⟩ := a
  have hn := Voucher.single h hd
  have hs0 : 0≤s := by linarith
  have := strip_pos hd hz
  have e := reward_measured hp h f hd hz hx hs (by positivity) read
  have e' := (Rat.cast_le (K:=ℝ)).mpr e
  rw [measured,missing,hn,tent,mul_min_of_nonneg _ _ (Rat.cast_nonneg.mpr hs0)]
  norm_num only [Nat.cast_one,one_mul,show ¬(1:ℕ)=2 by decide,show ¬(1:ℕ)=3 by decide,
    ite_false,sub_zero]
  rw [Rat.cast_add,Rat.cast_min] at e'
  rw [hn] at e'
  push_cast at e'
  convert e' using 3 <;> ring

theorem point_measured {s₀ : ℚ} {cut : Bool} {r : ℕ → ℚ} {D : Prop}
    (hd : d∈B.all) (hz : d.inside z) (hs : 1/2≤s) (clip : s=1 → cut) (earn : D → Earns p d)
    (g : (Region.shifted s₀ s 1 2 cut).holds W.V e.F.toSubfield x 1)
    (read : alignedRead O B true b x z (z*s/6) d r) :
    measured s d z + credit d D ≤ (amount d.k r:ℝ) := by
  simp only [Region.holds,div_one] at g
  unfold credit
  split
  next h => exact measured_earned hd hz g.2.1 hs (earn h) read
  next =>
    rw [add_zero]
    have a := period_base O
    exact incoming.shifted_ordinary read (Table.strip_listed B hd) (strip_normal hd)
      (strip_primary hd) g.2.1 (by linarith) (strip_pos hd hz).le (g.2.2.1 O.lift a)
      (fun h => g.2.2.2 (clip h) O.lift a)

theorem point_inactive {r : ℕ → ℚ} {D : Prop}
    (hd : d∈B.all) (hz : d.inside z) (hs : 0≤s) (earn : D → Earns p d)
    (g : (Region.pole s 1 2 0).holds W.V e.F.toSubfield x 1)
    (read : alignedRead O B false b x z 0 d r) :
    Profile.silent s d + credit d D ≤ (amount d.k r:ℝ) := by
  unfold credit
  split
  next u =>
    obtain ⟨a,hp,h,f⟩ := earn u
    have k := Voucher.single h hd
    have v := reward_free hp h f hd hz ((show W.V.At s x from g.1.ge).weaken hs) read
    simpa [Profile.silent,k]
      using (Rat.cast_le (K:=ℝ)).mpr v
  next =>
    rw [add_zero]
    exact incoming.pole_ordinary read (strip_normal hd) (strip_primary hd) hs
      (g.2 O.lift (period_base O))

theorem point_extra {u : ℕ} {r : ℕ → ℚ} {D : Prop}
    (hd : d∈B.all) (hz : d.inside z) (hp : 5≤p) (earn : D → Earns p d)
    (g : (Region.absent u).holds W.V e.F.toSubfield x 1)
    (read : alignedRead O B false b x z 0 d r) :
    credit d D ≤ (amount d.k r:ℝ) := by
  obtain ⟨h₀,_,j⟩ := g
  rw [ite_eq_left hp] at j
  unfold credit
  split
  next h =>
    obtain ⟨_,d',f,m⟩ := earn h
    have v := reward_free d' f m hd hz (W.V.unit h₀).ge read
    simpa only [Voucher.single f hd,Nat.cast_one,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr v
  next =>
    by_cases u : d.k=1
    · simpa using (Rat.cast_le (K:=ℝ)).mpr (first_free u (W.V.unit h₀).ge read)
    obtain ⟨a,c⟩ := strip_primary hd u
    unfold alignedRead at read
    rw [c,a] at read
    have q := read.free_primary
    have h := q.single (strip_normal hd) O.lift.full (q:=0) (y:=O.lift.ι x)
      (by simp) (by simp) (show P.Jet (O.lift.ι x) 0 0 0 from j O.lift (period_base O))
      (O.lift.at_iff.mpr (W.V.unit h₀).ge)
    simp [loss] at h
    exact_mod_cast h

end
end ABC3.Twelve

namespace ABC3.Twelve
open Period
open scoped Classical
noncomputable section

def coverStrip (f : Strip → ℝ → ℝ) (d : Strip) : List H.Piece :=
  [⟨d.start,d.stop,f d⟩]

theorem strip_valid {B : Profile} {d : Strip} (hd : d∈B.all) {f : Strip → ℝ → ℝ}
    (cont : Continuous (f d)) : ∀ a ∈ coverStrip f d, a.valid d := by
  simp only [coverStrip,List.mem_singleton]
  rintro _ rfl
  refine ⟨le_rfl,?_,le_rfl,cont⟩
  have u := (B.band_info d hd).2.1.le
  unfold Strip.start Strip.stop
  dsimp only
  gcongr

theorem strip_read (f : Strip → ℝ → ℝ) {d : Strip} {z : ℚ} (hz : d.inside z) :
    H.readings (coverStrip f) d z=f d z := by
  simp [H.readings,coverStrip,H.Piece.atRat,show d.start ≤ z ∧ z < d.stop from hz]

theorem strip_volume (B : Profile) (f : Strip → ℝ → ℝ) :
    H.integral B.bands (coverStrip f)=volume B f := by
  simp [H.integral,coverStrip,H.Piece.value,Profile.pieces,volume,
    Strip.start,Strip.stop,Strip.lower,Strip.upper]

def bonusMass (B : Profile) (f : Strip → Prop) :=
  (B.all.map fun d => if f d then d.mass else 0).sum

theorem add_reward (B : Profile) (f : Strip → ℝ → ℝ) (g : Strip → Prop)
    (c : ∀ d, Continuous (f d)) :
    volume B (fun d z => f d z + credit d (g d))=volume B f + bonusMass B g := by
  rw [volume,volume,bonusMass,← List.sum_map_add]
  congr 1
  refine List.map_congr_left ?_
  intro d hd
  obtain ⟨a,b,_⟩ := B.band_info d hd
  have h := a.trans b
  have f0 : 0<d.lower := by unfold Strip.lower;positivity
  have f1 : 0<d.upper := by unfold Strip.upper;positivity
  rw [area.add f0 f1 (c _) continuous_const,area.const f0 f1]
  unfold credit
  split
  · simp only [Strip.mass,Strip.lower,Strip.upper,one_div,inv_div]
  · simp

theorem Leg.region_ordinary (l : Leg) {p : ℕ} (hp : 5≤p) (m : ℕ) :
    l.region p m = if l.active then
      Region.shifted (l.depth m) (l.depth m) 1 2 (decide (l.depth m=1))
    else Region.pole (l.poleDepth m) 1 2 0 := by
  have h : p≠2 := by omega
  have a : (m:ℚ)/2=1 ↔ m=2 := by rw [div_eq_iff (by norm_num : (2:ℚ)≠0),one_mul];norm_cast
  have b : (2:ℚ)*m/2=m := by ring
  have c : (2:ℚ)*m/12=m/6 := by ring
  cases l <;> simp [Leg.region,Region.cyclic,Region.atPole,Region.both,Region.doublePole,
    hp,h,Leg.depth,Leg.poleDepth,Leg.active,Leg.q,Leg.h,a,b,c]

theorem Leg.ref_ordinary (l : Leg) (m : ℕ) :
    (Demand.occurs l m).reference = if l.active then l.depth m else 0 := by
  cases l <;> simp [Demand.reference,Leg.weight,Leg.active,Leg.depth,Leg.q];ring

theorem Leg.ref_nonneg (l : Leg) (m : ℕ) : 0≤(Demand.occurs l m).reference := by
  rw [l.ref_ordinary]
  unfold Leg.depth
  split <;> positivity

theorem Leg.price_ordinary (l : Leg) (m : ℕ) :
    ABC3.Twelve.charge (Demand.occurs l m).reference=l.charge m := by
  rw [l.ref_ordinary,ABC3.Twelve.charge,Leg.charge]
  split <;> push_cast <;> ring

theorem Leg.bonus_account (l : Leg) (B : Profile) {p m : ℕ} (hp : 5≤p) (hm : 0<m)
    (bonus : ℝ) :
    localTarget B (.occurs l m) p (Demand.occurs l m).reference bonus ≤
      volume B (l.ordinary m)+bonus := by
  have v := ordinary_floor B l hp hm
  rw [l.ref_eq] at v
  rw [localTarget,Leg.price_ordinary,Demand.amount,Demand.reference,Demand.coefficient]
  push_cast
  linarith only [v]

end
end ABC3.Twelve

namespace ABC3.Twelve
open Period
open scoped Classical
noncomputable section
variable {B : Profile} {p : ℕ} (g : Strip → Prop)

def rewards (f : Strip → ℝ → ℝ) (d : Strip) (z : ℝ) :=
  f d z + credit d (g d)

theorem earn_region (hp : 5 ≤ p) (cert : ∀ d∈B.all, g d → Earns p d)
    (l : Leg) {m : ℕ} (hm : 0<m) :
    Enough B p (l.region p m) (Demand.occurs l m).reference
      (localTarget B (.occurs l m) p (Demand.occurs l m).reference (bonusMass B g)) := by
  let f := rewards g (l.ordinary m)
  have h (d : Strip) : Continuous (f d) := (l.continuous_ordinary _ _).add continuous_const
  refine ⟨coverStrip f,fun d hd => strip_valid hd (h d),?_,?_⟩
  · intro d hd sign z hz E _ _ _ t τ e v W R K _ _ P O b x z0 r read
    rw [strip_read f hz]
    unfold f rewards Leg.ordinary
    rw [l.region_ordinary hp] at z0 read ⊢
    rw [l.ref_ordinary] at read
    by_cases act : l.active
    · rw [ite_eq_left act] at z0
      rw [ite_eq_left act,ite_eq_left act] at read
      simp only [ite_eq_left act,scaleOrder,Region.content,mul_zero,Rat.cast_zero,zero_add]
      have hs : 1/2≤l.depth m := by
        unfold Leg.depth
        gcongr
        exact_mod_cast l.q_pos hm
      exact point_measured hd hz hs (fun a => decide_eq_true a) (cert d hd) z0 read
    · rw [ite_eq_right act] at z0
      rw [ite_eq_right act,ite_eq_right act,mul_zero,zero_div] at read
      simp only [ite_eq_right act,scaleOrder,Region.content,mul_zero,Rat.cast_zero,zero_add]
      exact point_inactive hd hz (by unfold Leg.poleDepth;positivity) (cert d hd) z0 read
  · rw [strip_volume]
    unfold f rewards
    rw [add_reward B _ _ (l.continuous_ordinary m)]
    exact l.bonus_account B hp hm _

theorem earn_extra (hp : 5≤p) (cert : ∀ d∈B.all, g d → Earns p d) (u : ℕ) :
    Enough B p (.absent u) 0 (localTarget B .extra p 0 (bonusMass B g)) := by
  let f : Strip → ℝ → ℝ := fun _ _ => 0
  refine ⟨coverStrip (rewards g f),fun _ hd => strip_valid hd continuous_const,?_,?_⟩
  · intro d hd sign z hz E _ _ _ t τ e v W R K _ _ P O b x z0 r read
    rw [strip_read _ hz]
    rw [mul_zero,zero_div] at read
    simp only [rewards,f,zero_add,scaleOrder,Region.content,mul_zero,Rat.cast_zero]
    exact point_extra hd hz hp (cert d hd) z0 read
  · rw [strip_volume]
    unfold rewards
    rw [add_reward B _ _ (fun _ => continuous_const)]
    simp [localTarget,Demand.amount,Demand.reference,Demand.coefficient,charge,volume,area]

theorem ordinary_request (hp : 5≤p) (cert : ∀ d∈B.all, g d → Earns p d)
    (u : Demand) (valid : u.valid) :
    u.localBounds B p (bonusMass B g) u.reference := by
  apply request
  · cases u
    · exact le_rfl
    · exact Leg.ref_nonneg _ _
  · exact sub_le_self _ (by unfold penalty;split_ifs <;> norm_num)
  · rintro rfl; rfl
  intro r a
  cases u with
  | extra =>
    obtain ⟨n,rfl⟩ := a
    exact ⟨le_rfl,earn_extra g hp cert n⟩
  | occurs l m =>
    change r = l.region p m at a
    subst r
    refine ⟨?_,earn_region g hp cert l valid⟩
    rw [l.region_ordinary hp,l.ref_ordinary];split <;> exact le_rfl

end
end ABC3.Twelve

