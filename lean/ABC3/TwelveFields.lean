import ABC3.TwelveTests

/-! Homogeneous representatives for the three cyclic and two dihedral tests. -/
namespace ABC3.Twelve
open NumberField
noncomputable section

namespace Test

def num (τ : Test) (t : Triple) : ℤ :=
  match τ with
  | B | S => t.a
  | C | D => -(t.a:ℤ)
  | X => t.b

def den (τ : Test) (t : Triple) : ℕ :=
  match τ with
  | B | S | X => t.c
  | C | D => t.b

def other (τ : Test) (t : Triple) : ℕ :=
  match τ with
  | B | S => t.b
  | C | D => t.c
  | X => t.a

theorem num_ne (τ : Test) (t : Triple) : τ.num t ≠ 0 := by
  have := t.ha; have := t.hb; cases τ <;> simp [num] <;> omega

theorem den_pos (τ : Test) (t : Triple) : 0 < τ.den t := by
  cases τ <;> first | exact t.hc | exact t.hb

theorem other_pos (τ : Test) (t : Triple) : 0 < τ.other t := by
  cases τ <;> first | exact t.ha | exact t.hc | exact t.hb

theorem difference (τ : Test) (t : Triple) : (τ.den t:ℤ)-τ.num t = τ.other t := by
  have := t.add
  cases τ <;> simp only [num,den,other] <;> omega

theorem reduced (τ : Test) (t : Triple) : (τ.num t).natAbs.Coprime (τ.den t) := by
  cases τ <;> simp only [num,den,Int.natAbs_neg,Int.natAbs_natCast] <;>
    first | exact t.ac | exact t.bc | exact t.cop

end Test

def Equations {E : Type} [Field E] (t : Triple) (τ : Test) (X Y : E) : Prop :=
  if τ.dihedral then
    (X^6+Y^6)^2=4*(τ.den t:E) ∧ (X^6-Y^6)^2=4*(τ.num t:E)
  else X^12=(τ.num t:E) ∧ Y^12=(τ.den t:E)

structure Cover (E : Type) [Field E] (t : Triple) (τ : Test) where
  ζ : E
  X : E
  Y : E
  prim : IsPrimitiveRoot ζ 12
  eqns : Equations t τ X Y

namespace Cover
variable {E : Type} [Field E] {t : Triple} {τ : Test}

theorem dihedralEq (e : Cover E t τ) (hd : τ.dihedral) :
    (e.X^6+e.Y^6)^2=4*(τ.den t:E) ∧ (e.X^6-e.Y^6)^2=4*(τ.num t:E) := by
  simpa only [Equations,hd,ite_true] using e.eqns

theorem cyclicEq (e : Cover E t τ) (hd : ¬τ.dihedral) :
    e.X^12=(τ.num t:E) ∧ e.Y^12=(τ.den t:E) := by
  simpa only [Equations,hd,Bool.false_eq_true,ite_false] using e.eqns

def map {F : Type} [Field F] (e : Cover E t τ) (g : E →+* F) : Cover F t τ where
  ζ := g e.ζ
  X := g e.X
  Y := g e.Y
  prim := e.prim.map_of_injective g.injective
  eqns := by
    unfold Equations
    split
    next h =>
      obtain ⟨a,b⟩ := e.dihedralEq h
      exact ⟨by simpa [map_ofNat] using congrArg g a,by simpa [map_ofNat] using congrArg g b⟩
    next h =>
      obtain ⟨a,b⟩ := e.cyclicEq h
      exact ⟨by simpa using congrArg g a,by simpa using congrArg g b⟩

theorem equations_exist (t : Triple) (τ : Test) (F : Type) [Field F] [IsAlgClosed F] :
    ∃ X Y : F, Equations t τ X Y := by
  unfold Equations
  by_cases h : τ.dihedral
  · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (τ.den t:F) (by decide : 0 < 2)
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (τ.num t:F) (by decide : 0 < 2)
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a+b) (by decide : 0 < 6)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (a-b) (by decide : 0 < 6)
    refine ⟨x,y,?_⟩
    rw [ite_eq_left h,hx,hy,← ha,← hb]; constructor <;> ring
  · obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (τ.num t:F) (by decide : 0 < 12)
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (τ.den t:F) (by decide : 0 < 12)
    exact ⟨x,y,by rw [ite_eq_right h]; exact ⟨hx,hy⟩⟩

theorem exists_field (t : Triple) (τ : Test) :
    ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ), Nonempty (Cover F t τ) := by
  let K := AlgebraicClosure ℚ
  obtain ⟨x,y,h⟩ := equations_exist t τ K
  have nz : (Polynomial.cyclotomic 12 K).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (by decide : 0 < 12)).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ nz
  have pr := Polynomial.isRoot_cyclotomic_iff.mp hz
  let s : Set K := {z,x,y}
  have : Finite s := (show s.Finite by unfold s; simp).to_subtype
  let F := FiniteGaloisIntermediateField.adjoin ℚ s
  have sub : s ⊆ F.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin ℚ s
  let X : F := ⟨x,sub (by simp [s])⟩
  let Y : F := ⟨y,sub (by simp [s])⟩
  let Z : F := ⟨z,sub (by simp [s])⟩
  let g := F.toIntermediateField.val
  have p : IsPrimitiveRoot (g Z) 12 := pr
  refine ⟨F,⟨⟨Z,X,Y,p.of_map_of_injective g.injective,?_⟩⟩⟩
  unfold Equations at h ⊢
  split at h <;> rename_i eh
  · rw [ite_eq_left eh]
    constructor <;> apply g.injective <;> simp only [map_add,map_sub,map_pow,map_mul,
      map_natCast,map_intCast,map_ofNat]
    · exact h.1
    · exact h.2
  · rw [ite_eq_right eh]
    constructor <;> apply g.injective <;> simp only [map_pow,map_natCast,map_intCast]
    · exact h.1
    · exact h.2

theorem totallyComplex [NumberField E] (e : Cover E t τ) : IsTotallyComplex E :=
  nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide : 2<12) e.prim)

variable [CharZero E] (e : Cover E t τ)
theorem product (hd : τ.dihedral) : e.X^6 * e.Y^6 = (τ.other t:E) := by
  obtain ⟨a,b⟩ := e.dihedralEq hd
  have eq : (τ.den t:E)-(τ.num t:E)=τ.other t := by exact_mod_cast τ.difference t
  rw [← eq]
  linear_combination a/4-b/4

theorem apart : e.X^12 ≠ e.Y^12 := by
  by_cases hd : τ.dihedral
  · obtain ⟨a,b⟩ := e.dihedralEq hd
    have u : (τ.den t:E) ≠ 0 := by exact_mod_cast (τ.den_pos t).ne'
    have w : (τ.num t:E) ≠ 0 := by exact_mod_cast τ.num_ne t
    have m : e.X^6+e.Y^6 ≠ 0 := by
      intro h;rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at a
      exact (mul_ne_zero (by norm_num) u) a.symm
    have n : e.X^6-e.Y^6 ≠ 0 := by
      intro h;rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at b
      exact (mul_ne_zero (by norm_num) w) b.symm
    rw [← sub_ne_zero,show e.X^12-e.Y^12=(e.X^6+e.Y^6)*(e.X^6-e.Y^6) by ring]
    exact mul_ne_zero m n
  · obtain ⟨a,b⟩ := e.cyclicEq hd
    have eq : (τ.den t:E)-(τ.num t:E)=τ.other t := by exact_mod_cast τ.difference t
    rw [a,b,ne_comm,← sub_ne_zero,eq]
    exact_mod_cast (τ.other_pos t).ne'

theorem nonzero : e.X ≠ 0 ∧ e.Y ≠ 0 := by
  by_cases hd : τ.dihedral
  · have h : e.X^6 * e.Y^6 ≠ 0 := by rw [e.product hd];exact_mod_cast (τ.other_pos t).ne'
    exact ⟨fun x => h (by simp [x]),fun y => h (by simp [y])⟩
  · obtain ⟨a,b⟩ := e.cyclicEq hd
    have u : (τ.den t:E) ≠ 0 := by exact_mod_cast (τ.den_pos t).ne'
    have w : (τ.num t:E) ≠ 0 := by exact_mod_cast τ.num_ne t
    exact ⟨fun x => w (by rw [← a,x];simp),fun y => u (by rw [← b,y];simp)⟩

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField IntermediateField
noncomputable section

/-- Representatives modulo sign for the primitive indices at conductor 12. -/
def rep : Fin 2 → ℕ := ![1,5]

theorem rep_profile (j : Fin 2) : 0 < rep j ∧ rep j < 6 ∧ (rep j).Coprime 12 := by
  revert j; decide +kernel

theorem rep_inj : Function.Injective rep := by
  have : ∀ i j : Fin 2, rep i = rep j → i=j := by decide +kernel
  exact fun _ _ e => this _ _ e

theorem rep_complete (j : ℕ) (hj : j < 12) (hp : j.Coprime 12) :
    ∃ a : Fin 2, j = rep a ∨ j+rep a=12 := by
  have all : ∀ u : Fin 12, u.val.Coprime 12 →
      ∃ a : Fin 2, u.val = rep a ∨ u.val+rep a=12 := by decide +kernel
  exact all ⟨j,hj⟩ hp

theorem rep_in_list (j : Fin 2) : rep j ∈ ([1,5] : List ℕ) := by
  revert j;decide +kernel

def traceCoord {E : Type} [Field E] (z : E) := z + z⁻¹

theorem trace_inv {E : Type} [Field E] (z : E) : traceCoord z⁻¹ = traceCoord z := by
  unfold traceCoord; rw [inv_inv,add_comm]

theorem trace_eq {E : Type} [Field E] {z y : E} (hz : z ≠ 0) (hy : y ≠ 0) :
    traceCoord z = traceCoord y ↔ z=y ∨ z*y=1 := by
  constructor
  · intro h
    have t : (z-y)*(z*y-1)=0 := by
      unfold traceCoord at h
      field_simp at h
      linear_combination h
    simpa [sub_eq_zero] using (mul_eq_zero.mp t)
  · rintro (rfl|h)
    · rfl
    · rw [eq_inv_of_mul_eq_one_left h,trace_inv]

theorem root_decompose {E : Type} [Field E] {z y : E}
    (h : IsPrimitiveRoot z 12) (g : IsPrimitiveRoot y 12) :
    ∃ i : Fin 2, y = z ^ rep i ∨ y = (z ^ rep i)⁻¹ := by
  obtain ⟨j,b,e⟩ := h.eq_pow_of_pow_eq_one g.pow_eq_one
  have cp := (h.pow_iff_coprime (by decide) j).mp (e.symm ▸ g)
  obtain ⟨i,q|q⟩ := rep_complete j b cp
  · exact ⟨i, .inl (by rw [← e,q])⟩
  · refine ⟨i,.inr (eq_inv_of_mul_eq_one_left ?_)⟩
    rw [← e,← pow_add,q,h.pow_eq_one]

theorem trace_rep_inj {E : Type} [Field E] {z : E} (h : IsPrimitiveRoot z 12) :
    Function.Injective (fun i => traceCoord (z^rep i)) := by
  intro i j he
  obtain ⟨il,ih,_⟩ := rep_profile i
  obtain ⟨jl,jh,_⟩ := rep_profile j
  have ne := h.ne_zero (by decide)
  rcases (trace_eq (pow_ne_zero _ ne) (pow_ne_zero _ ne)).mp he with q|q
  · exact rep_inj (h.pow_inj (by omega) (by omega) q)
  · rw [← pow_add] at q
    exact (h.pow_ne_one_of_pos_of_lt (by omega : rep i+rep j ≠ 0) (by omega) q).elim

namespace Cover
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : Triple} {τ : Test}
variable (e : Cover E t τ)

def F : IntermediateField ℚ E := IntermediateField.adjoin ℚ {traceCoord e.ζ}

def gen : e.F := ⟨traceCoord e.ζ,mem_adjoin_simple_self ℚ _⟩

theorem has_auto (i : Fin 2) : ∃ σ : E ≃ₐ[ℚ] E, σ e.ζ = e.ζ ^ rep i := by
  have irr := Polynomial.cyclotomic.irreducible_rat (n:=12) (by decide)
  have hp := e.prim.pow_of_coprime _ (rep_profile i).2.2
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _)
  rw [← e.prim.minpoly_eq_cyclotomic_of_irreducible irr,
    hp.minpoly_eq_cyclotomic_of_irreducible irr]
  exact minpoly.aeval _ _

def auto (i : Fin 2) : E ≃ₐ[ℚ] E := (e.has_auto i).choose
theorem auto_spec (i : Fin 2) : e.auto i e.ζ = e.ζ ^ rep i := (e.has_auto i).choose_spec

def emb (i : Fin 2) : e.F →ₐ[ℚ] E :=
  (e.auto i).toAlgHom.comp e.F.val

theorem emb_spec (i : Fin 2) : e.emb i e.gen = traceCoord (e.ζ ^ rep i) := by
  change e.auto i (e.ζ + e.ζ⁻¹) = _
  rw [map_add,map_inv₀,e.auto_spec];rfl

omit [IsGalois ℚ E] in
theorem ext_gen {φ ψ : e.F →ₐ[ℚ] E} (h : φ e.gen = ψ e.gen) : φ = ψ := by
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact h

theorem bij : Function.Bijective e.emb := by
  constructor
  · intro i j h
    apply trace_rep_inj e.prim
    change traceCoord (e.ζ^rep i) = traceCoord (e.ζ^rep j)
    rw [← e.emb_spec,← e.emb_spec,h]
  · intro φ
    let g := φ.liftNormal E
    have hp : IsPrimitiveRoot (g e.ζ) 12 := e.prim.map_of_injective g.injective
    obtain ⟨i,he⟩ := root_decompose e.prim hp
    refine ⟨i,e.ext_gen ?_⟩
    have lift := φ.liftNormal_commutes E e.gen
    change g (e.ζ+e.ζ⁻¹) = φ e.gen at lift
    rw [e.emb_spec,← lift,map_add,map_inv₀]
    change _ = traceCoord (g e.ζ)
    rcases he with h|h
    · rw [h]
    · rw [h,trace_inv]

def embeddings : Fin 2 ≃ (e.F →ₐ[ℚ] E) := Equiv.ofBijective _ e.bij

theorem rank : Module.finrank ℚ e.F = 2 := by
  have eq := AlgHom.card_of_splits ℚ e.F E (fun x => by
    have h := Normal.splits (F:=ℚ) (K:=E) inferInstance (e.F.val x)
    rwa [minpoly.algHom_eq e.F.val e.F.val.injective] at h)
  rw [← eq,← Fintype.card_congr e.embeddings,Fintype.card_fin]

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E]

def wedge (x y : E × E) : E := x.1*y.2-x.2*y.1
def twist (z : E) (w : E × E) : E × E := (w.1+w.2,w.1*z+w.2*z⁻¹)
def ray (z x : E) := twist z (x,1)
def det (z : E) := z⁻¹ - z
def over [NumberField E] (F : IntermediateField ℚ E) (w : E × E) :=
  ∃ d : E, d ≠ 0 ∧ d*w.1 ∈ F ∧ d*w.2 ∈ F

theorem twist_wedge (z : E) (x y : E × E) :
    wedge (twist z x) (twist z y) = det z * wedge x y := by
  simp only [wedge,twist,det]
  ring

theorem twist_nonzero {z : E} (hd : det z ≠ 0) {w : E × E} (hw : w ≠ 0) :
    twist z w ≠ 0 := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  change w.1+w.2=0 at a
  change w.1*z+w.2*z⁻¹=0 at b
  have q : w.2 * det z=0 := by unfold det;linear_combination b-z*a
  have h := (mul_eq_zero.mp q).resolve_right hd
  apply hw
  exact Prod.ext (by simpa [h] using a) h

theorem det_ne {z : E} (h : IsPrimitiveRoot z 12) : det z ≠ 0 := by
  rw [det,sub_ne_zero]
  intro e
  apply h.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by decide)
  rw [pow_two]
  calc
    z*z = z⁻¹*z := by rw [e]
    _ = 1 := inv_mul_cancel₀ (h.ne_zero (by decide))

theorem ray_nonzero {z : E} (h : IsPrimitiveRoot z 12) (x : E) : ray z x ≠ 0 :=
  twist_nonzero (det_ne h) (by simp)

theorem conj_of_unit {x : ℂ} (hx : ‖x‖ = 1) : conj x = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simp [Complex.mul_conj',hx]

theorem conj_root {x : ℂ} (h : IsPrimitiveRoot x 12) : conj x = x⁻¹ :=
  conj_of_unit (h.norm'_eq_one (by decide))

namespace Cover
variable [NumberField E] {t : Triple} {τ : Test} (e : Cover E t τ)

def flag (k : ℕ) : E × E := ray e.ζ (e.ζ^k)

omit [NumberField E] in
theorem flag_nonzero (k : ℕ) : e.flag k ≠ 0 := ray_nonzero e.prim _

theorem conj_trace (φ : E →+* ℂ) :
    conj (φ (traceCoord e.ζ)) = φ (traceCoord e.ζ) := by
  have h : IsPrimitiveRoot (φ e.ζ) 12 := e.prim.map_of_injective φ.injective
  simp only [traceCoord,map_add,map_inv₀,conj_root h,inv_inv,add_comm]

theorem real_restriction (φ : E →+* ℂ) {x : E} (hx : x ∈ e.F) : conj (φ x) = φ x := by
  let ψ := (φ.comp e.F.val.toRingHom)
  have eq : (ComplexEmbedding.conjugate ψ).toRatAlgHom = ψ.toRatAlgHom := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact e.conj_trace φ
  exact DFunLike.congr_fun eq (⟨x,hx⟩ : e.F)

theorem real : IsTotallyReal e.F := by
  constructor
  intro v
  apply InfinitePlace.isReal_iff.mpr
  apply ComplexEmbedding.isReal_iff.mpr
  let φ := v.embedding
  let _ : Algebra e.F ℂ := φ.toAlgebra
  let ψ : E →ₐ[e.F] ℂ := IsAlgClosed.lift
  ext y : 1
  change conj (φ y) = φ y
  have c : ψ y.val = φ y := ψ.commutes y
  rw [← c]
  exact e.real_restriction ψ.toRingHom y.property

variable [IsGalois ℚ E]

omit [IsGalois ℚ E] in
theorem fixing {σ : E ≃ₐ[ℚ] E} (hs : σ ∈ e.F.fixingSubgroup) :
    σ e.ζ = e.ζ ∨ σ e.ζ = e.ζ⁻¹ := by
  have h := (IntermediateField.mem_fixingSubgroup_iff e.F σ).mp hs
    (traceCoord e.ζ) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have ne := e.prim.ne_zero (by decide)
  rw [traceCoord,map_add,map_inv₀] at h
  have nz : σ e.ζ ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ne
  exact ((trace_eq nz ne).mp h).imp_right eq_inv_of_mul_eq_one_left

theorem flag_over (k : ℕ) : over e.F (e.flag k) := by
  by_cases ha : (e.flag k).1 = 0
  · have hb : (e.flag k).2 ≠ 0 := fun r => e.flag_nonzero k (Prod.ext ha r)
    exact ⟨_,inv_ne_zero hb, by rw [ha,mul_zero];exact e.F.zero_mem,
      by rw [inv_mul_cancel₀ hb]; exact e.F.one_mem⟩
  refine ⟨_,inv_ne_zero ha, by rw [inv_mul_cancel₀ ha]; exact e.F.one_mem, ?_⟩
  rw [← IsGalois.fixedField_fixingSubgroup e.F, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rcases e.fixing hσ with h|h
  · simp [flag,ray,twist,h]
  · change σ ((e.ζ^k+1)⁻¹*(e.ζ^k*e.ζ+1*e.ζ⁻¹)) =
      ((e.ζ^k+1)⁻¹*(e.ζ^k*e.ζ+1*e.ζ⁻¹))
    simp only [map_mul,map_add,map_inv₀,map_pow,map_one,h,inv_inv,inv_pow,one_mul]
    have hn := e.prim.ne_zero (by decide)
    have hh : e.ζ^k+1≠0 := ha
    have hi : (e.ζ^k)⁻¹+1 ≠ 0 := by
      have v := (map_ne_zero_iff σ σ.injective).mpr hh
      simpa only [map_add,map_pow,map_one,h,inv_pow] using v
    simp only [inv_mul_eq_div]
    rw [div_eq_div_iff hi hh]
    field_simp
    ring

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve

open NumberField
noncomputable section
variable {E : Type} [Field E]

def partner (z : E) := z*z^2

theorem phi12 {z : E} (h : IsPrimitiveRoot z 12) : (z^2)^2-z^2+1=0 := by
  have a : z^6-1 ≠ 0 := sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have b : z^2+1 ≠ 0 := by
    intro t
    have n := h.pow_ne_one_of_pos_of_lt (by decide : (4:ℕ)≠0) (by decide)
    apply n
    linear_combination (z^2-1)*t
  have u := h.pow_eq_one
  apply (mul_eq_zero.mp (show (z^6-1)*(z^2+1)*((z^2)^2-z^2+1)=0 by
    linear_combination u)).resolve_left (mul_ne_zero a b)

theorem det_partner {z : E} (h : IsPrimitiveRoot z 12) :
    det z * partner z = 1 := by
  rw [det,partner,← mul_assoc,sub_mul,inv_mul_cancel₀ (h.ne_zero (by decide)),← pow_two]
  linear_combination -phi12 h

namespace Place
variable [NumberField E] (v : FinitePlace E)

theorem neg (x : E) : v (-x) = v x := v.val.map_neg _
theorem sub (x y : E) : v (x-y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg]
  exact (v.add_le _ _).trans (by rw [neg])

theorem nat (x : ℕ) : v (x:E) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f:=v) (by rw [map_zero,map_one];norm_num)
    (map_one _) v.add_le

theorem integer (x : ℤ) : v (x:E) ≤ 1 := by
  cases x with
  | ofNat n => simpa using nat v n
  | negSucc n => simpa only [Int.cast_negSucc,neg,Nat.cast_add_one] using nat v (n+1)

theorem pow_unit {n : ℕ} (hn : 0 < n) {x : E} (hx : x^n=1) : v x = 1 := by
  apply (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hn.ne').mp
  rw [← map_pow,hx,map_one]

theorem root {z : E} (h : IsPrimitiveRoot z 12) : v z = 1 :=
  pow_unit v (by decide) h.pow_eq_one

theorem pow_int {x : E} {n : ℕ} (hn : 0 < n) (h : v (x^n) ≤ 1) : v x ≤ 1 := by
  by_contra! e
  rw [map_pow] at h
  exact (not_le_of_gt (one_lt_pow₀ e hn.ne')) h

theorem det_norm {z : E} (h : IsPrimitiveRoot z 12) : v (det z)=1 := by
  have hz := root v h
  have a : v (det z) ≤ 1 :=
    (sub v _ _).trans (by rw [map_inv₀,hz,inv_one,max_self])
  have hs : v (partner z) ≤ 1 := by
    rw [partner,map_mul,map_pow,hz,one_pow,mul_one]
  have prod := congrArg v (det_partner h)
  rw [map_mul,map_one] at prod
  exact le_antisymm a (by nlinarith [apply_nonneg v (det z)])

theorem untwist (x y z : E) : (twist z (x,y)).2 - (twist z (x,y)).1*z = y*det z := by
  simp only [twist,det]; ring

theorem twisted_size {z : E} (h : IsPrimitiveRoot z 12) (x y : E) :
    max (v (twist z (x,y)).1) (v (twist z (x,y)).2) = max (v x) (v y) := by
  have hz := root v h
  have hi : v z⁻¹ = 1 := by rw [map_inv₀,hz,inv_one]
  apply le_antisymm
  · apply max_le (v.add_le x y)
    exact (v.add_le _ _).trans (by simp only [map_mul,hz,hi,mul_one]; exact le_rfl)
  · have h1 := sub v ((twist z (x,y)).1*z⁻¹) (twist z (x,y)).2
    have h2 := sub v (twist z (x,y)).2 ((twist z (x,y)).1*z)
    have e : (twist z (x,y)).1*z⁻¹ - (twist z (x,y)).2 = x*det z := by simp only [twist,det];ring
    rw [e,map_mul,map_mul,det_norm v h,hi,mul_one,mul_one] at h1
    rw [untwist,map_mul,map_mul,det_norm v h,hz,mul_one,mul_one,max_comm] at h2
    exact max_le h1 h2

end Place

namespace Cover
variable [CharZero E] {t : Triple} {τ : Test} (e : Cover E t τ)

def u := (e.X^6-e.Y^6)/2
def r := (e.X^6+e.Y^6)/2

theorem plus : e.r + e.u = e.X^6 := by unfold r u;ring
theorem minus : e.r - e.u = e.Y^6 := by unfold r u;ring
theorem u_sq (h : τ.dihedral) : e.u^2 = (τ.num t:E) := by
  unfold u
  rw [div_pow,(e.dihedralEq h).2]
  ring
theorem r_sq (h : τ.dihedral) : e.r^2 = (τ.den t:E) := by
  unfold r
  rw [div_pow,(e.dihedralEq h).1]
  ring

end Cover
namespace Cover
variable [NumberField E] {t : Triple} {τ : Test} (e : Cover E t τ)

theorem integral (v : FinitePlace E) : v e.X ≤ 1 ∧ v e.Y ≤ 1 := by
  by_cases h : τ.dihedral
  · have r := Place.pow_int v (x:=e.r) (n:=2) (by decide) (by rw [e.r_sq h]; exact Place.nat _ _)
    have u := Place.pow_int v (x:=e.u) (n:=2) (by decide) (by rw [e.u_sq h]; exact Place.integer _ _)
    constructor
    · apply Place.pow_int v (n:=6) (by decide)
      rw [← e.plus]
      exact (v.add_le _ _).trans (max_le r u)
    · apply Place.pow_int v (n:=6) (by decide)
      rw [← e.minus]
      exact (Place.sub _ _ _).trans (max_le r u)
  · obtain ⟨a,b⟩ := e.cyclicEq h
    constructor
    · apply Place.pow_int v (n:=12) (by decide)
      rw [a]; exact Place.integer _ _
    · apply Place.pow_int v (n:=12) (by decide)
      rw [b]; exact Place.nat _ _

theorem flag_size (k : ℕ) (v : FinitePlace E) :
    max (v (e.flag k).1) (v (e.flag k).2)=1 := by
  rw [flag,ray,Place.twisted_size v e.prim,map_pow,Place.root v e.prim,one_pow,map_one,max_self]

end Cover
end
end ABC3.Twelve

