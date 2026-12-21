import ABC3.TwelveStatic
namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}


def opposite {R : Type} (pred : R → R → Prop) : R → R → Prop := fun X Y => pred Y X

structure Axis (O : W.Orbit (e.localPi p) (d.label sg) P) (pred : R → R → Prop)
    (u : Lag) (s : ℚ) where
  valid : W.prior (d.label sg) u
  coeff : P.S
  height : O.lift.view.At s (O.low u coeff)
  pos : 0<s
  vanish : ∀ X Y : P.S, pred X Y → O.low u (X+coeff*Y)=0

namespace Axis
variable {u v : Lag} {a b : ℚ} {pred : R → R → Prop}

def ofEq (prior : W.prior (d.label sg) u) {m n : K}
    (hm : O.lift.view.ν m=0) (hn : O.lift.view.ν n=a) (ha : 0<a)
    (eq : ∀ X Y : P.S, pred X Y → m*O.low u X+n*O.low u Y=0) : Axis O pred u a := by
  let r := n/m
  let F := O.lift.view
  have e : F.ν r=a := by rw [show r=n/m from rfl,F.div hn (F.unit hm),sub_zero]
  have k : ∃ c : P.S, O.low u c=r := O.onto u prior _
    (show 0≤F.ν r by rw [e];exact_mod_cast ha.le)
  refine ⟨prior,k.choose,?_,ha,?_⟩
  · rw [k.choose_spec];exact e.ge
  intro X Y h
  rw [map_add,map_mul,k.choose_spec]
  apply mul_left_cancel₀ (F.nz (F.unit hm))
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (F.nz (F.unit hm)),mul_zero]
  exact eq _ _ h

theorem depth (g : Axis O pred u a) (h : pred X Y) :
    O.lift.view.At a (O.low u X) := by
  have eq := g.vanish X Y h
  rw [map_add,map_mul] at eq
  rw [eq_neg_of_add_eq_zero_left eq]
  exact (g.height.right (O.low_at g.valid Y)).neg

theorem later (g : Axis O pred u a) (h : pred X Y) :
    O.lift.view.At (step p) (P.θ X+P.θ g.coeff*P.θ Y) := by
  let Z := X+g.coeff*Y
  have v := Cover.power_reduction O g.valid Z
  have t : O.low u Z=0 := g.vanish X Y h
  rw [t,zero_pow (Lag.pos W.V.prime u).ne',sub_zero] at v
  unfold Z at v
  simpa only [Subring.coe_add,Subring.coe_mul,map_add,map_mul] using v

theorem positive (g : Axis O pred u a) : 0 < O.lift.view.ν (P.θ g.coeff) := by
  have e := Cover.prior_eval O g.valid g.coeff g.height
  have h : 0 < min (step p) (u.power p*a) := lt_min (ram_spec W.V.prime).2.2.1
    (mul_pos (by exact_mod_cast Lag.pos W.V.prime u) g.pos)
  exact lt_of_lt_of_le (by exact_mod_cast h :
    (0:WithTop ℚ)<↑(min (step p) (u.power p*a))) e

theorem low_positive (g : Axis O pred u a) (pr : W.prior (d.label sg) v) :
    0 < O.lift.view.ν (O.low v g.coeff) := by
  have h := Cover.power_reduction O pr g.coeff
  by_contra! n
  have t : O.lift.view.ν (O.low v g.coeff)=0 := le_antisymm n (O.integral v pr g.coeff)
  have z : O.lift.view.ν (O.low v g.coeff ^ v.power p)=0 := by
    rw [O.lift.view.ν.map_pow,t,nsmul_zero]
  have y := O.lift.view.ν.map_sub_eq_of_lt_right
    (show O.lift.view.ν (O.low v g.coeff ^ v.power p)<O.lift.view.ν (P.θ g.coeff)
      by rw [z];exact g.positive)
  exact (ram_spec W.V.prime).2.2.1.not_ge (h.le (O.lift.view.unit (y.trans z)))

end Axis

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.PrimeVal
variable {E : Type} [Field E] {p : ℕ} (V : PrimeVal E p)
variable {x y m n : E} {d t : ℚ}

theorem posMul (hm : 0<V.ν m) (hn : 0<V.ν n) : 0<V.ν (m*n) := by
  rw [V.ν.map_mul];exact hm.trans_le (le_add_of_nonneg_right hn.le)

theorem posSub (hm : 0<V.ν m) (hn : 0<V.ν n) : 0<V.ν (m-n) :=
  (lt_min hm hn).trans_le (V.ν.map_sub _ _)

theorem unitDet (hm : 0<V.ν m) (hn : 0<V.ν n) : V.ν (1-m*n)=0 := by
  rw [V.ν.map_sub_eq_of_lt_left (by rw [V.one];exact V.posMul hm hn),V.one]

theorem at_pos (h : 0<V.ν x) : V.At 0 x := by rw [At,WithTop.coe_zero];exact h.le

theorem two_lines (hm : 0<V.ν m) (hn : 0<V.ν n)
    (f : V.At d (x+m*y)) (g : V.At d (y+n*x)) : V.At d x ∧ V.At d y := by
  have e := V.unit (V.unitDet hm hn)
  have a := f.sub (g.left (V.at_pos hm))
  have b := g.sub (f.left (V.at_pos hn))
  rw [show x+m*y-m*(y+n*x)=(1-m*n)*x by ring] at a
  rw [show y+n*x-n*(x+m*y)=(1-m*n)*y by ring] at b
  exact ⟨by simpa using a.cancel e,by simpa using b.cancel e⟩

theorem direction {a b : E} (hx : V.ν a=t) (hy : V.ν b=t)
    (hm : 0<V.ν m) (hn : 0<V.ν n) (hu : 0<V.ν x) :
    ∃ z : E, 0<V.ν z ∧ ∀ U W : E, a*U-m*b*W + x*(b*W-n*a*U)=0 → U+z*W=0 := by
  let k := (x-m)*(b/(a*(1-x*n)))
  have v := V.unit (V.unitDet hu hn)
  have r := V.mul hx v
  rw [add_zero] at r
  have g := V.div hy r
  rw [sub_self,WithTop.coe_zero] at g
  refine ⟨k,?_,?_⟩
  · unfold k;rw [V.ν.map_mul,g,add_zero];exact V.posSub hu hm
  intro U W e
  apply mul_left_cancel₀ (V.nz r)
  unfold k
  rw [mul_add,mul_zero,mul_assoc (x-m),mul_left_comm _ (x-m),← mul_assoc _ (b/_),
    mul_div_cancel₀ _ (V.nz r)]
  linear_combination e

end ABC3.Twelve.PrimeVal

namespace ABC3.Twelve.FiniteCost
open Period NumberField
noncomputable section
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [CommRing R] [Field K] {P : Slot R K} {t : Triple} {τ : Test} {e : Cover E t τ}
  {p : ℕ} {v : FinitePlace E} {W : Completion e.fields p v}
  {B : Profile} {d : Strip} {sg inv : Bool} {x : E} {z w T : ℚ}
  {O : W.Orbit (e.localPi p) (d.label sg) P}
  {X Y : P.S} {u l h : ℕ} {M : Anchor}

namespace Axis
variable {u v : Lag} {a b : ℚ} {pred : R → R → Prop}

theorem jointly (f : Axis O pred u a) (g : Axis O (opposite pred) v b)
    (h : pred X Y) : P.At (step p) X ∧ P.At (step p) Y :=
  O.lift.view.two_lines f.positive g.positive (f.later h) (g.later (X:=Y) (Y:=X) h)

theorem meet (g : Axis O (opposite pred) v b)
    (h : pred X Y) (val : W.V.ν x=T) (ht : 0<T)
    (zero : P.θ (X+O.lift.ι x*Y)=0) : P.At (step p) Y := by
  have x0 : 0<O.lift.view.ν (O.lift.eval x) := by rw [O.lift.evaluated,val];exact_mod_cast ht
  rw [map_add,map_mul] at zero
  exact (O.lift.view.two_lines x0 g.positive
    (by rw [PrimeVal.At,show P.θ X+O.lift.eval x*P.θ Y=0 from zero];simp)
    (g.later (X:=Y) (Y:=X) h)).2

end Axis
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

namespace Axis
variable {u v j k : Lag} {a b r s : ℚ} {pred : R → R → Prop}
variable (f : Axis O pred u a) (g : Axis O (opposite pred) v b)

def pulled (U V : R) :=
  ∃ X Y : P.S, pred X Y ∧
    (1-(f.coeff:R)*g.coeff)*X=O.gen u*U-(f.coeff:R)*O.gen v*V ∧
    (1-(f.coeff:R)*g.coeff)*Y=O.gen v*V-(g.coeff:R)*O.gen u*U

theorem transform (h : pred X Y) :
    ∃ U V : P.S, (1-(f.coeff:R)*g.coeff)*X=O.gen u*(U:R)-(f.coeff:R)*O.gen v*V ∧
      (1-(f.coeff:R)*g.coeff)*Y=O.gen v*(V:R)-(g.coeff:R)*O.gen u*U := by
  obtain ⟨U,hU⟩ := (O.ker _ f.valid _).mp (f.vanish X Y h)
  obtain ⟨Z,hZ⟩ := (O.ker _ g.valid _).mp (g.vanish Y X h)
  have u₀ : (X:R)+(f.coeff:R)*Y=O.gen u*(U:R) := congrArg Subtype.val hU
  have v₀ : (Y:R)+(g.coeff:R)*X=O.gen v*(Z:R) := congrArg Subtype.val hZ
  refine ⟨U,Z,?_,?_⟩
  · linear_combination u₀ - (f.coeff:R)*v₀
  · linear_combination v₀ - (g.coeff:R)*u₀

include f in
theorem gen_earlier (prior : W.prior (d.label sg) j) (h : j.s<u.s) :
    O.lift.view.ν (O.low j (O.gen u))=(step p:WithTop ℚ) := by
  change P.v _=_
  rw [O.cross j prior u f.valid (by rintro rfl;omega),Completion.contact,
    ite_eq_right h.ne,Nat.sub_eq_zero_of_le h.le,pow_zero,div_one,Cover.ramification W];rfl

theorem next (n : Axis O pred j r) (hu : j.s<u.s) (hv : j.s<v.s) :
    ∃ c : K, 0<O.lift.view.ν c ∧
      ∀ X Y U V : P.S, pred X Y →
      (1-(f.coeff:R)*g.coeff)*X=O.gen u*(U:R)-(f.coeff:R)*O.gen v*V →
      (1-(f.coeff:R)*g.coeff)*Y=O.gen v*(V:R)-(g.coeff:R)*O.gen u*U →
      O.low j U+c*O.low j V=0 := by
  have z : 0<O.lift.view.ν (O.low j n.coeff) :=
    (show (0:WithTop ℚ)<↑r by exact_mod_cast n.pos).trans_le n.height
  obtain ⟨m,a₀,h⟩ := O.lift.view.direction (f.gen_earlier n.valid hu) (g.gen_earlier n.valid hv)
    (f.low_positive n.valid) (g.low_positive n.valid) z
  refine ⟨m,a₀,?_⟩
  intro X Y U Z c ex ey
  have xx : (1-f.coeff*g.coeff)*X=O.gen u*U-f.coeff*O.gen v*Z := Subtype.ext ex
  have yy : (1-f.coeff*g.coeff)*Y=O.gen v*Z-g.coeff*O.gen u*U := Subtype.ext ey
  have e₁ := congrArg (O.low j) xx
  have e₂ := congrArg (O.low j) yy
  have e₃ := n.vanish X Y c
  apply h
  simp only [map_mul,map_sub,map_one,map_add] at e₁ e₂ e₃
  rw [← e₁,← e₂,mul_left_comm (O.low j n.coeff),← mul_add,e₃,mul_zero]

theorem step_one {m : K} (prior : W.prior (d.label sg) j)
    (hm : 0<O.lift.view.ν m) (h : O.low j X+m*O.low j Y=0) :
    ∃ c : K, 0 < O.lift.view.ν c ∧ O.lift.view.At (step p) (P.θ X + c*P.θ Y) := by
  obtain ⟨r,hr,le⟩ : ∃ r : ℚ, 0<r ∧ O.lift.view.At r m := by
    by_cases b : m=0
    · exact ⟨1,by norm_num,by simp [PrimeVal.At,b]⟩
    obtain ⟨r,v⟩ := O.lift.view.exists_val b
    exact ⟨r,by rw [v,← WithTop.coe_zero,WithTop.coe_lt_coe] at hm;exact hm,v.ge⟩
  obtain ⟨w,hw⟩ := O.onto j prior m hm.le
  have w0 : O.lift.view.At r (O.low j w) := by rw [hw];exact le
  let a : Axis O (fun x y => O.low j X+m*O.low j Y=0 ∧ x=X ∧ y=Y) j r :=
    ⟨prior,w,w0,hr,by
      rintro A B ⟨z,eq₁,eq₂⟩
      rw [show A=X from Subtype.ext eq₁,show B=Y from Subtype.ext eq₂,map_add,map_mul,hw];exact z⟩
  exact ⟨P.θ w,a.positive,a.later ⟨h,rfl,rfl⟩⟩

include f g in
theorem pair_twice (n : Axis O pred j r) (m : Axis O (opposite pred) k s)
    (order : max j.s k.s < min u.s v.s) (h : pred X Y) :
    P.At (2*step p) X ∧ P.At (2*step p) Y := by
  obtain ⟨U,Z,a₀,b₀⟩ := f.transform g h
  obtain ⟨r,rp,rg⟩ := f.next g n (by omega) (by omega)
  obtain ⟨s,sp,sg⟩ := g.next f m (by omega) (by omega)
  obtain ⟨r',hr,low₁⟩ := step_one n.valid rp (rg X Y U Z h a₀ b₀)
  have rev := mul_comm (g.coeff:R) f.coeff
  obtain ⟨s',hs,low₂⟩ := step_one m.valid sp
    (sg Y X Z U h (by rw [rev];exact b₀) (by rw [rev];exact a₀))
  obtain ⟨x,y⟩ := O.lift.view.two_lines hr hs low₁ low₂
  have hu : P.At (step p) (O.gen u) := Cover.gen_min O f.valid
  have hv : P.At (step p) (O.gen v) := Cover.gen_min O g.valid
  have a1 := hu.mul (show P.At (step p) U from x)
  have b1 := hv.mul (show P.At (step p) Z from y)
  have q : P.ord (1-(f.coeff:R)*g.coeff)=(↑(0:ℚ):WithTop ℚ) := by
    rw [Slot.ord,map_sub,map_one,map_mul,WithTop.coe_zero]
    exact O.lift.view.unitDet f.positive g.positive
  have r0 := ((Slot.integral_at f.coeff.property).mul b1)
  have s0 := ((Slot.integral_at g.coeff.property).mul a1)
  rw [zero_add,← mul_assoc] at r0 s0
  have x0 := a1.sub r0
  have y0 := b1.sub s0
  rw [← a₀] at x0
  rw [← b₀] at y0
  simpa only [sub_zero,two_mul] using And.intro (x0.of_mul q) (y0.of_mul q)

end Axis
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
namespace Axis
variable {u v : Lag} {a b m n : ℚ} {pred : R → R → Prop} {r : ℕ → ℚ} {k : ℕ}
variable (f : Axis O pred u a) (g : Axis O (opposite pred) v b)

theorem transformed (inRead : P.Reads pred 1 (O.lift.ι x) k r) :
    P.Reads (fun _ _ => True) ((O.gen u:R)*(1-(g.coeff:R)*O.lift.ι x))
      ((O.gen v:R)*(O.lift.ι x-(f.coeff:R))) k r := by
  have nz : P.ord (1-(f.coeff:R)*g.coeff)=0 := by
    rw [Slot.ord,map_sub,map_one,map_mul]
    exact O.lift.view.unitDet f.positive g.positive
  intro w hw
  obtain ⟨X,Y,c,hX,hY,Z,e₁,eq⟩ := inRead w hw
  obtain ⟨A,B,a',b'⟩ := f.transform g (X:=⟨X,hX⟩) (Y:=⟨Y,hY⟩) c
  refine ⟨A,B,trivial,A.property,B.property,(1-(f.coeff:R)*g.coeff)*Z,?_,
    by rw [P.ord_mul,nz,zero_add,eq]⟩
  dsimp only at a' b' ⊢
  linear_combination (1-(f.coeff:R)*g.coeff)*e₁ - a' - (O.lift.ι x)*b'

include f g in
theorem all_layers (main : d.j=1) (inRead : P.Reads pred 1 (O.lift.ι x) k r)
    (hk : Period.Normal k) (val : W.V.ν x=T) (hx : 0<T)
    (j : P.Jet (O.lift.ι x) 0 m n)
    (hm : m ≤ -step p) (hn : n≤2*m) :
    k*step p + loss k m n 0 ≤ amount k r := by
  have read := f.transformed g inRead
  have pos := (ram_spec W.V.prime).2.2.1.le
  have hb : step p ≤ -m := by linarith
  have hc : 2*(-m) ≤ -n := by linarith
  have q : P.Decay (O.lift.ι x) 0 (-m) (-n) := by simpa [Decay] using j
  have fixed (y : P.S) : P.Decay y 0 (-m) (-n) :=
    (P.fil_zero.mpr y.property).jet _ _
  have q₁ : P.Decay (1:R) 0 (-m) (-n) := (P.fil_zero.mpr P.S.one_mem).jet _ _
  have q₂ := (fixed g.coeff).mul q hc
  rw [zero_add] at q₂
  have lagOk (z : Lag) (e : W.prior (d.label sg) z) :
      O.lift.view.ν (P.θ (O.gen z))=(step p:WithTop ℚ) := by
    rw [Cover.gen_value O e,contactSize,ite_eq_right]
    rcases e.1 with p|⟨_,q⟩
    · exact p.ne'
    · change ABC3.Twelve.rep z.label.1 < ABC3.Twelve.rep (position d.j) at q
      rw [main,show ABC3.Twelve.rep (position 1)=1 from rfl] at q
      exact False.elim (not_lt_of_ge (rep_profile z.label.1).1 q)
  have a₀ := gen_decay O.lift.full (lagOk _ f.valid) (O.gen u).property pos hb hc
  have a₁ := gen_decay O.lift.full (lagOk _ g.valid) (O.gen v).property pos hb hc
  have first := a₀.mul (q₁.sub q₂) hc
  have second := a₁.mul (q.sub (fixed f.coeff)) hc
  rw [add_zero] at first second
  have vx : 0<O.lift.view.ν (O.lift.eval x) := by rw [O.lift.evaluated,val];exact_mod_cast hx
  have zero : P.ord (1-(g.coeff:R)*O.lift.ι x)=0 := by
    rw [Slot.ord,map_sub,map_one,map_mul];exact O.lift.view.unitDet g.positive vx
  have vf : P.ord ((O.gen u:R)*(1-(g.coeff:R)*O.lift.ι x))=(step p:WithTop ℚ) := by
    rw [P.ord_mul,zero,add_zero];exact lagOk _ f.valid
  obtain ⟨y,e,j⟩ := decay_quotient O.lift.full vf first second (pos.trans hb) hc
  simpa only [neg_neg] using read.single hk O.lift.full vf e j second.val

end Axis
end
end ABC3.Twelve.FiniteCost

