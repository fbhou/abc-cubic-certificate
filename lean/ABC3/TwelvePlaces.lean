import ABC3.TwelveUniform
import ABC3.TwelveGeometry

/-! To expose both choices of the split coordinates we use the relative
coefficient formula over ℚ(ζ). Each pair of labels has the same evaluated
marks, orders and restriction to the totally real field. -/
namespace ABC3.Twelve
open NumberField
noncomputable section

abbrev Label := Fin 2 × Bool
def index (i : Label) : ℕ := if i.2 then 12-rep i.1 else rep i.1

theorem index_ok (i : Label) : 0 < index i ∧ index i<12 ∧ (index i).Coprime 12 := by
  revert i;decide +kernel

theorem index_inj : Function.Injective index := by
  have : ∀ i j : Label, index i=index j → i=j := by decide +kernel
  exact fun _ _ h => this _ _ h

theorem index_exhaust {k : ℕ} (hk : k<12) (c : k.Coprime 12) :
    ∃ i : Label, index i=k := by
  obtain ⟨j,a|a⟩ := rep_complete k hk c
  · exact ⟨(j,false),a.symm⟩
  · exact ⟨(j,true),by change 12-rep j=k;omega⟩

namespace Cover
variable {E : Type} [Field E] [NumberField E] {t : Triple} {τ : Test}
  (e : Cover E t τ)

def L : IntermediateField ℚ E := IntermediateField.adjoin ℚ {e.ζ}
def generator : e.L := ⟨e.ζ,IntermediateField.mem_adjoin_simple_self ℚ _⟩
theorem ζ_mem : e.ζ ∈ e.L := e.generator.property
theorem sub : e.F ≤ e.L :=
  IntermediateField.adjoin_simple_le_iff.mpr (e.L.add_mem e.ζ_mem (e.L.inv_mem e.ζ_mem))

variable [IsGalois ℚ E]
theorem has_label (i : Label) : ∃ σ : E ≃ₐ[ℚ] E, σ e.ζ = e.ζ ^ index i := by
  have irr := Polynomial.cyclotomic.irreducible_rat (n:=12) (by decide)
  have hp := e.prim.pow_of_coprime _ (index_ok i).2.2
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _)
  rw [← e.prim.minpoly_eq_cyclotomic_of_irreducible irr,
    hp.minpoly_eq_cyclotomic_of_irreducible irr]
  exact minpoly.aeval _ _

def aut (i : Label) := (e.has_label i).choose
theorem aut_eq (i : Label) : e.aut i e.ζ=e.ζ^index i := (e.has_label i).choose_spec
def label (i : Label) : e.L →ₐ[ℚ] E := (e.aut i).toAlgHom.comp e.L.val

theorem aut_signed (i : Label) :
    e.aut i e.ζ = if i.2 then (e.ζ^rep i.1)⁻¹ else e.ζ^rep i.1 := by
  rw [e.aut_eq,index]
  split
  next =>
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel (by have := (rep_profile i.1).2.1;omega),e.prim.pow_eq_one]
  next => rfl

theorem label_restrict (i : Label) :
    (e.aut i).toAlgHom.comp e.F.val=e.emb i.1 := by
  apply e.ext_gen
  rw [e.emb_spec]
  change e.aut i (e.ζ+e.ζ⁻¹) = _
  rw [map_add,map_inv₀,e.aut_signed]
  split
  · exact trace_inv _
  · rfl

theorem bij_label : Function.Bijective e.label := by
  constructor
  · intro i j h
    have a : e.aut i e.ζ=e.aut j e.ζ := DFunLike.congr_fun h e.generator
    rw [e.aut_eq,e.aut_eq] at a
    exact index_inj (e.prim.pow_inj (index_ok i).2.1 (index_ok j).2.1 a)
  · intro φ
    let g := φ.liftNormal E
    have h : IsPrimitiveRoot (g e.ζ) 12 := e.prim.map_of_injective g.injective
    obtain ⟨k,hk,eq⟩ := e.prim.eq_pow_of_pow_eq_one h.pow_eq_one
    obtain ⟨i,rfl⟩ := index_exhaust hk ((e.prim.pow_iff_coprime (by decide) k).mp (eq.symm ▸ h))
    refine ⟨i,?_⟩
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change e.aut i e.ζ=φ e.generator
    have q : g e.ζ=φ e.generator := φ.liftNormal_commutes E e.generator
    rw [e.aut_eq,eq,q]

def labels : Label ≃ (e.L →ₐ[ℚ] E) := Equiv.ofBijective e.label e.bij_label

theorem label_rank : Module.finrank ℚ e.L=4 := by
  have eq := AlgHom.card_of_splits ℚ e.L E (fun x => by
    have h := Normal.splits (F:=ℚ) (K:=E) inferInstance (e.L.val x)
    rwa [minpoly.algHom_eq e.L.val e.L.val.injective] at h)
  rw [← eq,← Fintype.card_congr e.labels]
  decide

theorem aut_L (i : Label) (x : E) (hx : x ∈ e.L) : e.aut i x ∈ e.L := by
  have h : e.L ≤ e.L.comap (e.aut i).toAlgHom := IntermediateField.adjoin_simple_le_iff.mpr
    (show e.aut i e.ζ∈e.L by rw [e.aut_eq];exact pow_mem e.ζ_mem _)
  exact h hx

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem primitive_power {k i j : ℕ} (h : IsPrimitiveRoot z k) (hk : 0 < k) :
    z^i=z^j ↔ i ≡ j [MOD k] := by
  have e (a : ℕ) : z^(a%k)=z^a := by rw [h.eq_orderOf,pow_mod_orderOf]
  rw [← e i,← e j]
  exact ⟨h.pow_inj (Nat.mod_lt _ hk) (Nat.mod_lt _ hk), fun g => congrArg (z^·) g⟩

namespace PrimeVal
variable (V)

theorem z_unit (hz : IsPrimitiveRoot z 12) (k : ℕ) :
    V.ν (z^k)=0 := by simpa using V.pow (V.of_pow_one (by decide) hz.pow_eq_one) k

theorem z_test (hz : IsPrimitiveRoot z 12) (i j : ℕ)
    (near : 0 < V.ν (z^i-z^j)) : i ≡ j [MOD conductor p] := by
  have h := V.z_unit hz j
  have nz := V.nz (V.unit h)
  have u := (conductor_spec V.prime).2.2
  let q := 12/conductor p
  have r : conductor p*q=12 := Nat.mul_div_cancel' (conductor_spec V.prime).2.1
  have qp : q≠0 := by intro e;rw [e,mul_zero] at r;contradiction
  have eq : (z^i/z^j)^12=1 := by
    rw [div_pow,pow_right_comm z i,pow_right_comm z j,hz.pow_eq_one,one_pow,one_pow,div_one]
  rw [← V.ratio_depth h] at near
  have a : ((z^i/z^j)^q)^(conductor p)=1 := by rw [← pow_mul,mul_comm q,r,eq]
  have b : (z^i/z^j)^q=1 := by
    by_contra n
    obtain ⟨t,ht⟩ := V.exists_val (sub_ne_zero.mpr
      (show z^i/z^j≠1 from fun e => n (by rw [e,one_pow])))
    have d := (V.near_one (V.of_pow_one (by decide) eq).ge ht.ge q).le (V.tame_sep a u n)
    exact near.not_ge (ht.le.trans (by exact_mod_cast d))
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz),← pow_mul,← pow_mul,
    primitive_power hz (by decide),← r] at b
  exact Nat.ModEq.mul_right_cancel' qp b

end PrimeVal
end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Finset
variable {p s q : ℕ}
def follows (p q : ℕ) (i j : Label) : Prop :=
  index i ≡ index j*q [MOD conductor p]

instance followsDecidable (p q : ℕ) (i j : Label) : Decidable (follows p q i j) := by
  unfold follows;infer_instance

def coset (p q : ℕ) (i : Label) := univ.filter (fun j => follows p q i j)

theorem coset_mem {i j : Label} : j∈coset p q i ↔ follows p q i j := by simp [coset]

theorem conductor_cases (hp : p.Prime) :
    (conductor p=3 ∧ ram p=2) ∨ (conductor p=4 ∧ ram p=2) ∨
    (conductor p=12 ∧ ram p=1) := by
  rcases small_or_large hp with rfl|rfl|h
  all_goals try decide
  exact .inr (.inr (large_step h).2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem count_table :
    ∀ C : Fin 13, ∀ e : Fin 3,
      ((C.val=3 ∧ e.val=2) ∨ (C.val=4 ∧ e.val=2) ∨ (C.val=12 ∧ e.val=1)) →
      ∀ r : Fin 12, r.val.Coprime C.val →
      ∀ i : Label, (univ.filter (fun j : Label => index i ≡ index j*r.val [MOD C.val])).card = e.val := by
  decide +kernel

theorem card_coset (hp : p.Prime) (s : ℕ) (i : Label) :
    (coset p (p^s) i).card = ram p := by
  have o := conductor_cases hp
  have g := conductor_spec hp
  let M := conductor p
  let u := p^s % M
  have h : u < M := Nat.mod_lt _ (by unfold M;omega)
  have c : u.Coprime M := by
    have q := hp.coprime_iff_not_dvd.mpr g.2.2
    rw [Nat.Coprime,← Nat.gcd_rec M] 
    exact (q.pow_left s).symm
  have z := count_table ⟨M,by unfold M;omega⟩ ⟨ram p,by omega⟩ o
    ⟨u,by unfold M at h;omega⟩ c i
  rw [coset]
  refine Eq.trans (congrArg Finset.card (show _ = univ.filter
    (fun j : Label => index i ≡ index j*u [MOD M]) from ?_)) z
  apply Finset.filter_congr
  intro j _
  unfold follows
  have e : u ≡ p^s [MOD M] := Nat.mod_mod _ _
  exact ⟨fun h => h.trans (e.mul_left (index j)).symm,fun h => h.trans (e.mul_left (index j))⟩

theorem follows_self (p : ℕ) (i : Label) : follows p 1 i i := by simp [follows,Nat.ModEq]

theorem sign_unique (hp : p.Prime) (s : ℕ) (i : Label) (j : Fin 2) :
    ¬(follows p (p^s) i (j,true) ∧ follows p (p^s) i (j,false)) := by
  rintro ⟨a,b⟩
  have h := Nat.ModEq.trans (Nat.ModEq.symm a) b
  have c := (hp.coprime_iff_not_dvd.mpr (conductor_spec hp).2.2).pow_left s
  have e := Nat.ModEq.cancel_right_of_coprime c.symm h
  have d : ∀ j : Fin 2, ∀ M : Fin 13,
    M.val=3 ∨ M.val=4 ∨ M.val=12 →
    ¬ index (j,true) ≡ index (j,false) [MOD M.val] := by decide +kernel
  have g := conductor_cases hp
  exact d j ⟨conductor p,by omega⟩ (by dsimp;omega) e

end ABC3.Twelve

/-! Coordinates for the coefficient fields in the relative spectral theorem.
Nothing in the definitions of Fields, component or Completion depends on
a cover, a triple or a family of interpolation polynomials. -/
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section

structure Fields (E : Type) [Field E] [NumberField E] where
  F : IntermediateField ℚ E
  L : IntermediateField ℚ E
  real : IsTotallyReal F
  sub : F ≤ L
  σ : Label → (E ≃ₐ[ℚ] E)
  paired : ∀ i : Fin 2, ∀ b : Bool, ∀ x ∈ F, σ (i,b) x=σ (i,false) x
  permutes : ∀ i x, x ∈ L → σ i x ∈ L
  embeddings : Function.Bijective (fun i => (σ i).toAlgHom.comp L.val)
  realEmbeddings : Function.Bijective (fun i => (σ (i,false)).toAlgHom.comp F.val)

variable {E : Type} [Field E] [NumberField E] {p : ℕ}

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} (e : Cover E t τ)
def fields : Fields E where
  F := e.F
  L := e.L
  real := e.real
  sub := e.sub
  σ := e.aut
  paired i b x hx := by
    have g := (e.label_restrict (i,b)).trans (e.label_restrict (i,false)).symm
    exact DFunLike.congr_fun g (⟨x,hx⟩ : e.F)
  permutes := e.aut_L
  embeddings := e.bij_label
  realEmbeddings := by
    convert e.bij using 1
    funext i;exact e.label_restrict (i,false)

end Cover

namespace Fields
open scoped Classical
/-- The component test in H §2.2. The high and low residue maps on L
agree after the indicated Frobenius power. Agreement on its valuation
ring includes agreement of the places. -/
def pairedAt (C : Fields E) (V : PrimeVal E p) (q : ℕ) (i j : Label) : Prop :=
  ∀ x ∈ C.L, V.At 0 (C.σ j x) → 0 < V.ν (C.σ i x-(C.σ j x)^q)

def component (C : Fields E) (V : PrimeVal E p) (q : ℕ) (i : Label) : Finset Label :=
  univ.filter (fun j => C.pairedAt V q i j)

theorem mem_component {C : Fields E} {V : PrimeVal E p} {q : ℕ} {i j : Label} :
    j ∈ C.component V q i ↔ C.pairedAt V q i j := by simp [component]

theorem self_component (C : Fields E) (V : PrimeVal E p) (i : Label) :
    i∈C.component V 1 i := mem_component.mpr fun x _ _ => by simp

end Fields

/-- Normalized completion and its ramification index as in the local
coefficient decomposition of H, §§2.2 and 10.2. Each residue embedding
has e lifts and positive valuations in L are at least 1/e. -/
structure Completion (C : Fields E) (p : ℕ) (v : FinitePlace E) where
  V : PrimeVal E p
  induces : ∀ x : E, ∀ r : ℚ, V.ν x=(r:WithTop ℚ) → -Real.log (v x) = weight v p * r
  e : ℕ
  pos : 0 < e
  lifts : ∀ i : Label, ∀ s : ℕ, (C.component V (p^s) i).card=e
  least : ∀ x ∈ C.L, 0 < V.ν x → V.At (1/e) x

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  {v : FinitePlace E} (H : Completion e.fields p v)

theorem component_sub (V : PrimeVal E p) (i : Label) (q : ℕ) :
    e.fields.component V q i ⊆ coset p q i := by
  intro j hj
  have hl : V.At 0 (e.fields.σ j e.ζ) := by
    change V.At 0 (e.aut j e.ζ)
    rw [e.aut_eq]; exact (V.unit (V.z_unit e.prim _)).ge
  have g := Fields.mem_component.mp hj e.ζ e.ζ_mem hl
  change 0<V.ν (e.aut i e.ζ-(e.aut j e.ζ)^q) at g
  rw [e.aut_eq,e.aut_eq,← pow_mul] at g
  exact coset_mem.mpr (V.z_test e.prim _ _ g)

theorem ramification : H.e=ram p := by
  apply le_antisymm
  · rw [← H.lifts (0,false) 0, ← card_coset H.V.prime 0 (0,false)]
    exact Finset.card_le_card (component_sub _ _ _)
  obtain ⟨π,hπ,vπ⟩ := e.uniformizer H.V
  have a := (H.least π (e.sub hπ) (by rw [vπ,← WithTop.coe_zero,WithTop.coe_lt_coe];exact (ram_spec H.V.prime).2.2.1)).le vπ
  rw [step,one_div_le_one_div (by exact_mod_cast H.pos)
          (by exact_mod_cast (ram_spec H.V.prime).1)] at a
  exact_mod_cast a

theorem component_eq (i : Label) (s : ℕ) :
    e.fields.component H.V (p^s) i=coset p (p^s) i := by
  apply eq_of_subset_of_card_le (component_sub _ _ _)
  rw [card_coset H.V.prime,H.lifts,ramification H]

theorem paired_iff (i j : Label) (s : ℕ) :
    e.fields.pairedAt H.V (p^s) i j ↔ follows p (p^s) i j := by
  rw [← Fields.mem_component, component_eq H,coset_mem]

end Cover
end
end ABC3.Twelve

