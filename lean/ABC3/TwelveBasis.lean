import ABC3.TwelveResidual
namespace ABC3.Twelve
variable {R K E : Type} [CommRing R] [Field K] [Field E] {p : ℕ}
  {V : PrimeVal E p} {P : Period.Slot R K} {L : Lift V P}
def incoming (L : Lift V P) (pre : R → R → Prop) (x : ℚ)
    (A : E × E) (n : ℕ) (r : ℕ → ℚ) :=
  P.Reads pre (P.T (x/2)*L.ι A.1) (P.T (-(x/2))*L.ι A.2) n r

def stretch {E : Type} [Field E] (u : E) (a : E × E) := (u*a.1,u*a.2)

variable {x δ : ℚ} {A : E × E} {c : E} {pre : R → R → Prop} {n : ℕ} {r : ℕ → ℚ}
theorem incoming.unscale (h : incoming L pre x (stretch c A) n r)
    (hc : V.ν c=δ) : incoming L pre x A n (fun i => r i-δ) := by
  unfold incoming stretch at h
  dsimp only at h
  rw [map_mul,map_mul,mul_left_comm,mul_left_comm (P.T (-(x/2)))] at h
  exact h.unscale L.full ((L.val _).trans hc)

theorem incoming.free (h : incoming L pre 0 A n r) :
    P.Reads pre (L.ι A.1) (L.ι A.2) n r := by
  simpa only [incoming,zero_div,neg_zero,P.Tzero,one_mul] using h

end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {H : Completion C p v} {i : Label} {π : E} (O : H.Orbit π i P)

namespace Completion.Orbit
variable {x t : ℚ} {u : Lag} {X Y : P.S} {A : E × E}
def gate (u : Lag) (x : ℚ) (A : E × E) (X Y : P.S) :=
  ∀ h : 0≤x, ABC3.Twelve.H.vanish O u x h A X Y

variable {O}
theorem gate.single {c : E} (h : O.gate u x (stretch c A) X Y) (ne : c≠0) :
    O.gate u x A X Y := by
  intro hx
  have q := h hx
  unfold ABC3.Twelve.H.vanish stretch at q
  dsimp only at q
  rw [map_mul,map_mul,mul_assoc,mul_assoc,mul_assoc,← mul_add] at q
  rw [ABC3.Twelve.H.vanish,mul_assoc]
  exact (mul_eq_zero.mp q).resolve_left ((map_ne_zero_iff O.lift.eval O.lift.eval.injective).mpr ne)

theorem gate.noShift (h : O.gate u 0 A X Y) :
    O.lift.eval A.1 * O.low u X + O.lift.eval A.2 * O.low u Y=0 := by
  have q := h le_rfl
  have g : (⟨P.T 0, P.bracket _ le_rfl⟩ : P.S)=1 := Subtype.ext P.Tzero
  rw [ABC3.Twelve.H.vanish,g,map_one,mul_one] at q
  exact q

theorem gate.left (prior : H.prior i u) (h : O.gate u x A X Y) (hx : 0≤x)
    (v : H.V.At t A.2) :
    O.lift.view.At (t-x/u.power p) (O.lift.eval A.1 * O.low u X) :=
  PrimeVal.gate_left (A:=(O.lift.eval A.1,O.lift.eval A.2)) (O.shift _ prior _ hx)
    (h hx) (O.lift.at_eval.mpr v) (O.low_at prior Y)

theorem gate.right (prior : H.prior i u) (h : O.gate u x A X Y) (hx : 0≤x)
    (v : H.V.At t A.1) :
    O.lift.view.At (t+x/u.power p) (O.lift.eval A.2 * O.low u Y) :=
  PrimeVal.gate_right (A:=(O.lift.eval A.1,O.lift.eval A.2)) (O.shift _ prior _ hx)
    (h hx) (O.lift.at_eval.mpr v) (O.low_at prior X)

theorem gate.left_unit (prior : H.prior i u) (h : O.gate u x A X Y) (hx : 0≤x)
    (v : H.V.At t A.2) (w : H.V.ν A.1=0) :
    O.lift.view.At (t-x/u.power p) (O.low u X) := by
  have e := O.lift.view.unit ((O.lift.evaluated _).trans w)
  simpa using (h.left prior hx v).cancel e

theorem gate.right_unit (prior : H.prior i u) (h : O.gate u x A X Y) (hx : 0≤x)
    (v : H.V.At t A.1) {d : ℚ} (w : H.V.ν A.2=d) :
    O.lift.view.At (t+x/u.power p-d) (O.low u Y) :=
  (h.right prior hx v).cancel ((O.lift.evaluated _).trans w)

end Completion.Orbit
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField
noncomputable section
variable {E : Type} [Field E] {j i : ℕ} {x y w z : E}

def rawPair (j i : ℕ) (x y : E) :=
  (x^j*hom j i (x^12) (y^12), y^j*hom j i (y^12) (x^12))

theorem stretch_pair (h : Table.listed j i) (x : E) (ne : y≠0) :
    rawPair j i x y=stretch (y^(12*i+j)) (pair j i (x/y)) := by
  have eq : (x/y)^12*y^12=x^12 := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ ne)]
  have a := hom_scale j i ((x/y)^12) 1 (y^12)
  have b := hom_scale j i 1 ((x/y)^12) (y^12)
  rw [one_mul,eq] at a b
  obtain ⟨u,v⟩ := Packet.projected (x/y) h
  simp only [rawPair,pair,stretch,a,b,u,v,pow_add,pow_mul,div_pow]
  ext <;> dsimp only
  · field_simp
  · ring

theorem stretch_turn (u : E) (a : E × E) (b : Bool) :
    turn b (stretch u a)=stretch u (turn b a) := by cases b <;> rfl
theorem turn_inverse (j i : ℕ) (x y : E) (b : Bool) :
    turn b (rawPair j i x y)=turn (!b) (rawPair j i y x) := by cases b <;> rfl

theorem flag_ratio (a : E) (hw : w^12=1) (j i : ℕ) :
    pair j i a =
      (w^j*(pair j i (a/w)).1,(pair j i (a/w)).2) := by
  have ne : w≠0 := fun e => by rw [e,zero_pow (by decide)] at hw;exact zero_ne_one hw
  simp only [pair,Packet.lead,Packet.trail,div_pow,hw,div_one]
  ext <;> dsimp only
  · field_simp

def transform (flag : Bool) (w : E) (a : E × E) : E × E :=
  if flag then (a.2, a.1/w - a.2) else a

theorem unflag (b : Bool) (hw : w^12=1) (h : Table.listed j i) (x : E) (ne : y≠0) :
    transform true (if b then (w^j)⁻¹ else w^j) (turn b (rawPair j i x y)) =
      stretch (y^(12*i+j)*(if b then w^j else 1)) (splitRow true b j i (x/y/w)) := by
  have hw0 : w≠0 := fun e => by rw [e,zero_pow (by decide)] at hw;exact zero_ne_one hw
  rw [stretch_pair h x ne,flag_ratio (x/y) hw]
  cases b <;> ext <;>
    simp only [transform,turn,stretch,splitRow,Bool.false_eq_true,ite_false,ite_true,
      Prod.fst_swap,Prod.snd_swap,div_inv_eq_mul,mul_one] <;> field_simp

def axes (z w : E) (flag : Bool) : (E × E) × (E × E) :=
  if flag then (ray z w,twist z (w,0))
  else (twist z (1,0),twist z (0,1))

theorem basis_formula (flag : Bool) (z : E) (hw : w≠0) (A : E × E) :
    H.combine (axes z w flag).1 (axes z w flag).2 (transform flag w A) = twist z A := by
  cases flag <;> ext <;> simp [H.combine,axes,transform,ray,twist] <;> field_simp <;> ring

namespace Cover
variable [NumberField E] [IsGalois ℚ E] {t : Triple} {τ : Test} (e : Cover E t τ)

theorem root_signed (hw : w^12=1) (i : Label) :
    e.aut i w = if i.2 then (w^rep i.1)⁻¹ else w^rep i.1 := by
  obtain ⟨k,_,rfl⟩ := e.prim.eq_pow_of_pow_eq_one hw
  rw [map_pow,e.aut_signed]
  split
  · rw [inv_pow,pow_right_comm]
  · rw [pow_right_comm]

def basis (w : E) (flag : Bool) : H.BasisRows E where
  first := (axes e.ζ w flag).1
  second := (axes e.ζ w flag).2
  coords a i := transform flag (e.aut a w) (turn a.2 (e.coords (rep a.1) i))

theorem basis_row (hw : w^12=1) (flag : Bool) (a : Label) (i : ℕ) :
    H.combine (rowMap (e.aut a).toAlgHom.toRingHom (e.basis w flag).first)
      (rowMap (e.aut a).toAlgHom.toRingHom (e.basis w flag).second)
      ((e.basis w flag).coords a i) = e.mark (rep a.1) i := by
  have hm (b : Bool) : rowMap (e.aut a).toAlgHom.toRingHom (axes e.ζ w b).1 =
      (axes (e.aut a e.ζ) (e.aut a w) b).1 ∧
      rowMap (e.aut a).toAlgHom.toRingHom (axes e.ζ w b).2 =
      (axes (e.aut a e.ζ) (e.aut a w) b).2 := by
    cases b <;> simp [axes,ray,rowMap,twist]
  have hn : w≠0 := fun h => by rw [h,zero_pow (by decide)] at hw;exact zero_ne_one hw
  have nz : e.aut a w≠0 := (map_ne_zero_iff _ (e.aut a).injective).mpr hn
  simp only [basis,(hm flag).1,(hm flag).2,basis_formula _ _ nz,mark,e.aut_signed]
  cases a with
  | mk i b => cases b <;> simp [turn,twist_inv]

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve.Cover
open NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {t : Triple} {τ : Test} (e : Cover E t τ) {w : E}

omit [IsGalois ℚ E] in
theorem integral_twist {x y : E} (hx : ∀ v : FinitePlace E, v x≤1)
    (hy : ∀ v : FinitePlace E, v y≤1) : H.integralPair (twist e.ζ (x,y)) :=
  fun v => max_le_iff.mp ((Place.twisted_size v e.prim x y).le.trans (max_le (hx v) (hy v)))

omit [IsGalois ℚ E] in
theorem in_field {x y : E} (hx : x∈e.L) (hy : y∈e.L) :
    (twist e.ζ (x,y)).1∈e.L ∧ (twist e.ζ (x,y)).2∈e.L :=
  ⟨e.L.add_mem hx hy,e.L.add_mem (e.L.mul_mem hx e.ζ_mem)
    (e.L.mul_mem hy (e.L.inv_mem e.ζ_mem))⟩

theorem basis_ok {M : H.Marks E} (hm : M.row=e.mark) (hw : w^12=1)
    {b : Bool} {q : ℚ} (hq : 0<q → b) :
    (e.basis w b).good e.fields M τ.shape.bands (ray e.ζ w) (q/6) := by
  have hwL : w∈e.L := by
    obtain ⟨k,_,rfl⟩ := e.prim.eq_pow_of_pow_eq_one hw
    exact pow_mem e.ζ_mem _
  have iu (v : FinitePlace E) : v w ≤ 1 := (Place.pow_unit v (by decide) hw).le
  have i₀ (v : FinitePlace E) : v 0 ≤ 1 := by simp
  have i₁ (v : FinitePlace E) : v 1 ≤ 1 := by simp
  have ax : (e.basis w b).first.1∈e.L ∧ (e.basis w b).first.2∈e.L := by
    cases b
    · exact e.in_field e.L.one_mem e.L.zero_mem
    · exact e.in_field hwL e.L.one_mem
  have ay : (e.basis w b).second.1∈e.L ∧ (e.basis w b).second.2∈e.L := by
    cases b
    · exact e.in_field e.L.zero_mem e.L.one_mem
    · exact e.in_field hwL e.L.zero_mem
  refine ⟨ax.1,ax.2,ay.1,ay.2,?_,?_,?_,?_,?_⟩
  · cases b
    · exact e.integral_twist i₁ i₀
    · exact e.integral_twist iu i₁
  · cases b
    · exact e.integral_twist i₀ i₁
    · exact e.integral_twist iu i₀
  · intro v
    cases b
    · change v (wedge (twist e.ζ (1,0)) (twist e.ζ (0,1)))=1
      rw [twist_wedge,map_mul,Place.det_norm v e.prim]
      simp [wedge]
    · change v (wedge (twist e.ζ (w,1)) (twist e.ζ (w,0)))=1
      rw [twist_wedge,map_mul,Place.det_norm v e.prim]
      simp [wedge,Place.pow_unit v (by decide) hw]
  · intro h
    have d := hq (by linarith)
    rw [d];simp [basis,axes,wedge,mul_comm]
  · intro d hd sign
    have a := e.basis_row hw b (d.label sign) d.i
    rw [show rep (d.label sign).1=d.j from rep_position (τ.shape.band_info d hd |>.2.2.1),← hm] at a
    exact a

def multiplier (e : Cover E t τ) (w : E) (flag inv : Bool) (a : Label) (i : ℕ) :=
  (if inv then e.X else e.Y)^(12*i+rep a.1) * (if flag && a.2 then w^rep a.1 else 1)

def chart (e : Cover E t τ) (w : E) (flag inv : Bool) :=
  if flag then e.X/e.Y/w else if inv then e.Y/e.X else e.X/e.Y

theorem coords_form (hw : w^12=1) (flag inv : Bool) (sep : flag → inv=false)
    (a : Label) (i : ℕ) (h : Table.listed (rep a.1) i) :
    (e.basis w flag).coords a i =
      stretch (e.multiplier w flag inv a i)
        (splitRow flag (a.2 ^^ inv) (rep a.1) i (e.chart w flag inv)) := by
  cases flag
  · cases inv
    · change turn a.2 (rawPair _ _ e.X e.Y) = _
      simpa only [multiplier,chart,Bool.false_eq_true,ite_false,Bool.false_and,mul_one,
        Bool.xor_false,splitRow] using
        (congrArg (turn a.2) (stretch_pair h e.X e.nonzero.2)).trans (stretch_turn _ _ _)
    · change turn a.2 (rawPair _ _ e.X e.Y) = _
      rw [turn_inverse,stretch_pair h _ e.nonzero.1,stretch_turn]
      simp only [chart,multiplier,splitRow,Bool.false_and,Bool.false_eq_true,ite_false,
        ite_true,mul_one,Bool.xor_true]
  · have d := sep rfl
    subst inv
    simp only [basis,e.root_signed hw,multiplier,chart,Bool.true_and,Bool.xor_false,
      Bool.false_eq_true,ite_false,ite_true]
    exact unflag _ hw h _ e.nonzero.2

end
end ABC3.Twelve.Cover

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {W : Completion C p v} {i : Label} {π : E}

def Region.toward : Region → Bool
 | .shifted .. | .flat .. => true
 | _ => false

theorem Region.active {g : Region} {q : ℚ} (hq : q≤g.depth) (h : 0<q) :
    g.toward := by
  cases g <;> simp [depth,toward] at hq ⊢ <;> linarith

def column (O : W.Orbit π i P) (B : Profile) (flag inv : Bool)
    (x : E) (z w : ℚ) (X Y : R) :=
  ∀ hX : X∈P.S, ∀ hY : Y∈P.S, ∀ u : Lag, W.prior i u →
    ∀ l∈B.bands (rep u.label.1), l.inside (z/u.power p) →
      O.gate u w (splitRow flag (u.label.2 ^^ inv) (rep u.label.1) l.i x) ⟨X,hX⟩ ⟨Y,hY⟩

def alignedRead (O : W.Orbit π i P) (B : Profile) (flag inv : Bool)
    (x : E) (z w : ℚ) (d : Strip) (r : ℕ → ℚ) :=
  incoming O.lift (column O B flag inv x z w) w
    (splitRow flag (i.2 ^^ inv) d.j d.i x) d.k r

def scaleOrder (g : Region) (d : Strip) := ((12*d.i+d.j:ℕ):ℚ)*g.content

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  {H : Completion e.fields p v} {w : E} {b : Bool} {g : Region}

structure Selection (H : Completion e.fields p v) (w : E) (g : Region) (inv : Bool) : Prop where
  root : w^12=1
  orientation : g.toward → inv=false
  val : H.V.ν (if inv then e.X else e.Y)=g.content
  normalized : g.holds H.V e.F.toSubfield (e.chart w g.toward inv) 1

theorem selection (fit : SectionAt H.V e.F.toSubfield e.X e.Y g w ∨
    (g.isPole ∧ w=1 ∧ SectionAt H.V e.F.toSubfield e.Y e.X g 1)) :
    ∃ b, Selection H w g b := by
  rcases fit with ⟨a,c,d⟩|⟨h,rfl,a,c,d⟩
  · refine ⟨false,a,fun _ => rfl,c,?_⟩
    cases g <;> simp only [Region.holds,Region.toward,chart,ite_true,ite_false,
      Bool.false_eq_true,div_one,scaled_power _ a] at d ⊢ <;> exact d
  · cases g <;> cases h
    exact ⟨true,a,by simp [Region.toward],c,d⟩

theorem Selection.val_mul (h : Selection H w g b) (a : Label) (k : ℕ) :
    H.V.ν (e.multiplier w g.toward b a k)=(((12*k+rep a.1:ℕ):ℚ)*g.content:ℚ) := by
  have t : H.V.ν (if g.toward && a.2 then w^rep a.1 else 1)=0 := by
    split
    · simpa using H.V.pow (H.V.of_pow_one (by decide) h.root) (rep a.1)
    · simp
  rw [multiplier,H.V.near_mul t,H.V.pow h.val]

theorem Selection.earlier (h : Selection H w g b) {z x : ℚ}
    {a : Label} {O : H.Orbit (e.localPi p) a P} {X Y : R}
    (old : ABC3.Twelve.H.earlier O τ.shape.bands (e.basis w g.toward) z x X Y) :
    column O τ.shape g.toward b (e.chart w g.toward b) z x X Y := by
  intro hx hy u prior l hl ins
  have j := rep_in_list u.label.1
  have m : l ∈ τ.shape.all := List.mem_flatMap.mpr ⟨_,j,hl⟩
  have hr := ((τ.shape.good _ j).2 l hl).1
  have list := Table.strip_listed _ m
  rw [hr] at list
  have t : O.gate u x ((e.basis w g.toward).coords u.label l.i) ⟨X,hx⟩ ⟨Y,hy⟩ :=
    fun hw => old hx hy hw u prior l hl ins
  rw [e.coords_form h.root _ _ h.orientation _ _ list] at t
  exact t.single (H.V.nz (h.val_mul u.label l.i))

theorem Selection.test (h : Selection H w g b) {z x : ℚ}
    {d : Strip} (hd : d∈τ.shape.all) {sg : Bool}
    {O : H.Orbit (e.localPi p) (d.label sg) P} {r : ℕ → ℚ}
    (test : ABC3.Twelve.H.tests O τ.shape.bands (e.basis w g.toward) d z x r) :
    alignedRead O τ.shape g.toward b (e.chart w g.toward b) z x d (fun k => r k-scaleOrder g d) := by
  have hr : rep (d.label sg).1=d.j := rep_position (τ.shape.band_info d hd).2.2.1
  have list := Table.strip_listed _ hd
  have a := test
  unfold ABC3.Twelve.H.tests at a
  have eq := e.coords_form h.root _ _ h.orientation (d.label sg) d.i (by rwa [hr])
  rw [hr] at eq
  rw [eq] at a
  have t := Period.Slot.Reads.mono a (fun X Y _ _ old => h.earlier old)
  have l := h.val_mul (d.label sg) d.i
  rw [hr] at l
  exact incoming.unscale t l

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open Period NumberField

theorem strip_normal {B : Profile} {d : Strip} (h : d∈B.all) :
    Normal d.k :=
  ⟨(B.band_info d h).2.2.2.1,(B.band_info d h).2.2.2.2.1⟩

theorem strip_primary {B : Profile} {d : Strip} (h : d∈B.all) (u : d.k≠1) :
    d.i=0 ∧ d.j=1 :=
  (B.band_info d h).2.2.2.2.2.1 (by have := (strip_normal h).1;omega)

theorem strip_pos {B : Profile} {d : Strip} (h : d∈B.all) {z : ℚ} (hz : d.inside z) :
    0<z := by
  have := (B.band_info d h).1
  exact lt_of_lt_of_le (by unfold Strip.start;positivity) hz.1

namespace Profile
set_option maxRecDepth 8192 in
theorem index_bounds (B : Profile) {d : Strip} (h : d∈B.all) :
    d.i≤B.depth d.j ∧ B.start d.j d.i≤d.l ∧ d.h≤B.stop d.j d.i := by
  have g : B.all.all (fun a =>
      decide (a.i≤B.depth a.j ∧ B.start a.j a.i≤a.l ∧ a.h≤B.stop a.j a.i)) := by
    cases B <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp g _ h)

theorem from_span (B : Profile) {j r : ℕ} {z : ℚ} (hr : r≤B.depth j)
    (lo : (B.start j r:ℚ)/200≤z) (hi : z<(B.stop j r:ℚ)/200) :
    ∃ d∈B.bands j, d.inside z ∧ d.i=r := by
  rw [bands]
  cases r with
  | zero =>
    by_cases a : j=1
    · subst j
      let l₁ := 1200-B.w
      let l₂ := 1200-B.v
      let l₃ := 1200+B.v
      let l₄ := 1200+B.w
      simp [start,stop] at lo hi
      by_cases u : z<(l₁:ℚ)/200
      · exact ⟨⟨1,0,1,200,l₁⟩,List.mem_append_left _ List.mem_cons_self,
          ⟨by simpa [Strip.start] using lo,u⟩,rfl⟩
      by_cases v : z<(l₂:ℚ)/200
      · exact ⟨⟨1,0,2,l₁,l₂⟩,List.mem_append_left _ (by simp [primary,l₁,l₂]),
          ⟨le_of_not_gt u,v⟩,rfl⟩
      by_cases w : z<(l₃:ℚ)/200
      · exact ⟨⟨1,0,3,l₂,l₃⟩,List.mem_append_left _ (by simp [primary,l₂,l₃]),
          ⟨le_of_not_gt v,w⟩,rfl⟩
      by_cases r : z<(l₄:ℚ)/200
      · exact ⟨⟨1,0,2,l₃,l₄⟩,List.mem_append_left _ (by simp [primary,l₃,l₄]),
          ⟨le_of_not_gt w,r⟩,rfl⟩
      exact ⟨⟨1,0,1,l₄,2200⟩,List.mem_append_left _ (by simp [primary,l₄]),
          ⟨le_of_not_gt r,by norm_num [Strip.stop] at hi ⊢;exact hi⟩,rfl⟩
    · refine ⟨⟨j,0,1,j*200,2400-j*200⟩,List.mem_append_left _ (by simp [primary,a]),?_,rfl⟩
      simpa [Strip.inside,Strip.start,Strip.stop,start,stop] using And.intro lo hi
  | succ r =>
    let d : Strip := ⟨j,r+1,1,B.start j (r+1),B.stop j (r+1)⟩
    refine ⟨d,List.mem_append_right _ ?_,⟨lo,hi⟩,rfl⟩
    exact List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩

end Profile

namespace Voucher
variable {B : Profile} {d : Strip} {z : ℚ} {a : Voucher}

theorem single (h : a.permitted d.j d.i) (hd : d∈B.all) : d.k=1 := by
  by_contra u
  obtain ⟨i,j⟩ := strip_primary hd u
  have := h.2.2.2.2.1
  tauto

theorem uses (h : a.permitted d.j d.i) (hd : d∈B.all) (hz : d.inside z) :
    ∃ l∈B.bands a.y, l.inside (z/a.q) ∧ l.i=a.r := by
  obtain ⟨dep,L,U⟩ := B.index_bounds hd
  obtain ⟨hp,_,_,_,_,_,_,_,p₁,p₂⟩ := h
  have u : a.covers B d.j d.i := by cases B <;> assumption
  obtain ⟨r,lo,hi⟩ := u dep
  have p : 0 < (a.q:ℚ) := by
    have : 0<a.p := by omega
    unfold q;positivity
  refine B.from_span r ?_ ?_
  · rw [le_div_iff₀ p,mul_comm,← mul_div_assoc]
    apply le_trans _ hz.1
    rw [Strip.start]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lo.trans L) (by norm_num)
  · rw [div_lt_iff₀ p,mul_comm,← mul_div_assoc]
    apply lt_of_lt_of_le hz.2
    rw [Strip.stop]
    exact div_le_div_of_nonneg_right (by exact_mod_cast U.trans hi) (by norm_num)

def lagOf (a : Voucher) (sign : Bool) : Lag :=
  ⟨(position a.y,sign ^^ a.swap),a.lag⟩

theorem earlier {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {t : Triple} {τ : Test} {e : Cover E t τ} {v : FinitePlace E}
    (W : Completion e.fields a.p v) (h : a.permitted d.j d.i) (hd : d∈B.all)
    (sign : Bool) : W.prior (d.label sign) (a.lagOf sign) := by
  obtain ⟨hp,_,u,l,_,y,m,_⟩ := h
  rw [Cover.prior_iff]
  refine ⟨.inl l,(signed_follow u a.q d.j a.y sign a.swap).mpr ?_⟩
  cases b : a.swap
  · rw [aligned_pos (B.strip_name _ hd) y.1,(large_step hp).2.1]
    simpa only [b,Bool.false_eq_true,ite_false,Nat.ModEq] using m
  · rw [aligned_neg u (B.strip_name _ hd) y.1,(large_step hp).2.1]
    simpa only [b,ite_true] using m

end Voucher
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField Period Real
noncomputable section

/-- An inequality on normalized columns, with the common content
restored once for each layer. -/
def Pointwise (B : Profile) (p : ℕ) (g : Region) (q : ℚ)
    (G : Strip → List H.Piece) :=
  ∀ d∈B.all, ∀ sign : Bool, ∀ z : ℚ, d.inside z →
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : Triple} {τ : Test}
    (e : Cover E t τ) {v : FinitePlace E} (W : Completion e.fields p v)
    {R K : Type} [CommRing R] [Field K] {P : Slot R K}
    (O : W.Orbit (e.localPi p) (d.label sign) P) (b : Bool) (x : E),
    g.holds W.V e.F.toSubfield x 1 →
    ∀ r, alignedRead O B g.toward b x z (z*q/6) d r →
      H.readings G d z ≤ (d.k:ℝ)*scaleOrder g d + amount d.k r

def Enough (B : Profile) (p : ℕ) (g : Region) (q : ℚ) (A : ℝ) :=
  ∃ G, (∀ d∈B.all, ∀ a∈G d, H.Piece.valid a d) ∧
    Pointwise B p g q G ∧ A ≤ H.integral B.bands G

variable {B : Profile} {p : ℕ} {g : Region} {q : ℚ} {A : ℝ}

theorem Enough.pays {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {t : Triple} {τ : Test} {e : Cover E t τ} {v : FinitePlace E}
    {W : Completion e.fields p v} {w : E} {b : Bool}
    (h : Enough τ.shape p g q A) (hq : q≤g.depth) (c : Cover.Selection (e:=e) W w g b) :
    e.supplies W q A w := by
  obtain ⟨G,valid,proof,integral⟩ := h
  refine ⟨e.basis w g.toward,e.basis_ok (M:=e.marks) rfl c.root (Region.active hq),
    G,valid,?_,integral⟩
  intro d hd sign z hz R K _ _ P O r test
  have check := c.test hd test
  rw [← mul_div_assoc] at check
  have bound := proof d hd sign z hz e W O b _ c.normalized _ check
  have k := τ.shape.band_info d hd
  have n : Normal d.k := ⟨k.2.2.2.1,k.2.2.2.2.1⟩
  rw [Period.Slot.amount_split n r (scaleOrder g d),Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact bound

theorem request (g : Demand) {bonus : ℝ} (n : 0≤q) (loss : g.reference-penalty p ≤ q)
    (zero : g=.extra → q=0)
    (cost : ∀ c : Region, g.allows p c →
      q≤c.depth ∧ Enough B p c q (localTarget B g p q bonus)) :
    g.localBounds B p bonus q := by
  refine ⟨n,loss,zero,?_⟩
  intro c hc
  obtain ⟨d,e⟩ := cost c hc
  refine ⟨d,?_⟩
  intro E _ _ _ t τ X h v W w fit
  subst B
  obtain ⟨_,z⟩ := Cover.selection fit
  exact e.pays d z

theorem Enough.weaken (h : Enough B p g q A) {C : ℝ} (hc : C≤A) : Enough B p g q C := by
  obtain ⟨G,d,e,f⟩ := h
  exact ⟨G,d,e,hc.trans f⟩

end
end ABC3.Twelve

