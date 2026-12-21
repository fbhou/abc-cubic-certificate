import ABC3.TwelvePlaces

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}


namespace Completion
variable (H : Completion C p v)

def Uniform (π : E) := π∈C.L ∧ ∀ i, H.V.ν (C.σ i π) = (↑(1/H.e:ℚ):WithTop ℚ)

/-- Contact at equal shift, expressed in units of the high slot. -/
def equalShift (π : E) (i j : Label) :=
  (H.V.ν (C.σ i π-C.σ j π)).untopD 0

/-- The monogenic different, via the derivative of the Eisenstein
polynomial at the prescribed uniformizer. -/
def different (π : E) (i : Label) :=
  ∑ j ∈ (C.component H.V 1 i).erase i, H.equalShift π i j

/-- Contact of distinct slots on the same component, in the units of
the first slot. The lags s and t are counted down from a common origin. -/
def contact (π : E) (s t : ℕ) (i j : Label) : ℚ :=
  if s=t then H.equalShift π i j else 1/H.e/(p:ℚ)^(s-t)

end Completion

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  (H : Completion e.fields p v)


def localPi (e : Cover E t τ) (p : ℕ) : E :=
  if p≥5 then p else e.ζ^conductor p-1

omit [NumberField E] [IsGalois ℚ E] in
theorem sixth_neg {z : E} (h : IsPrimitiveRoot z 12) : z^6 = -1 := by
  have n : z^6-1≠0 := sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have a : (z^6-1)*(z^6+1)=0 := by linear_combination h.pow_eq_one
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp a).resolve_left n)

omit [NumberField E] [IsGalois ℚ E] in
theorem pi_val2 {z : E} (V : PrimeVal E 2) (h : IsPrimitiveRoot z 12) :
    V.ν (z^3-1)=((1/2:ℚ):WithTop ℚ) := by
  have q : (z^3-1)^2 = -(2*z^3) := by linear_combination sixth_neg h
  have g : V.ν ((z^3-1)^2)=((1:ℚ):WithTop ℚ) := by
    rw [q,V.neg,V.ν.map_mul,V.z_unit h,add_zero]
    simpa using V.norm
  simpa using V.root (by decide) g

theorem pi_power (i : Label) :
    (e.aut i e.ζ ^ 4)^3=1 ∧ e.aut i e.ζ ^ 4≠1 := by
  have w : IsPrimitiveRoot (e.aut i e.ζ) 12 := e.prim.map_of_injective (e.aut i).injective
  exact ⟨by rw [← pow_mul,show 4*3=12 by rfl,w.pow_eq_one],w.pow_ne_one_of_pos_of_lt
    (by decide) (by decide)⟩

theorem uniform : H.Uniform (e.localPi p) := by
  constructor
  · change e.localPi p∈e.L
    unfold localPi
    split
    · exact natCast_mem _ _
    · exact e.L.sub_mem (pow_mem e.ζ_mem _) e.L.one_mem
  intro i
  change H.V.ν (e.aut i (e.localPi p)) = _
  rw [ramification H,localPi]
  split
  next hp => rw [map_natCast,H.V.norm,(large_step hp).2.2];norm_num
  next hp =>
    rw [map_sub,map_pow,map_one]
    rcases small_or_large H.V.prime with rfl|rfl|u
    · exact pi_val2 H.V (e.prim.map_of_injective (e.aut i).injective)
    · have g := pi_power (e:=e) i
      rw [show conductor 3=4 by rfl,H.V.p_sep g.1 g.2];norm_num [ram]
    · contradiction

theorem inertia_sep {i j : Label} (ne : i≠j) (hi : follows p 1 i j) :
    H.equalShift (e.localPi p) i j=delta p := by
  have sm : p=2 ∨ p=3 := by
    rcases small_or_large H.V.prime with h|h|h <;> try tauto
    apply False.elim;apply ne;apply index_inj
    unfold follows at hi
    rw [mul_one,(large_step h).2.1] at hi
    unfold Nat.ModEq at hi
    rwa [Nat.mod_eq_of_lt (index_ok i).2.1,Nat.mod_eq_of_lt (index_ok j).2.1] at hi
  have h : ¬p≥5 := by omega
  change (H.V.ν (e.aut i (e.localPi p)-e.aut j (e.localPi p))).untopD 0=delta p
  rw [localPi,ite_eq_right h,map_sub (e.aut i),map_sub (e.aut j),map_pow (e.aut i),map_pow (e.aut j),map_one (e.aut i),map_one (e.aut j),
    sub_sub_sub_cancel_right]
  rcases sm with rfl|rfl
  · have table : ∀ i j : Label, i≠j → follows 2 1 i j →
        index i*3 ≡ index j*3+6 [MOD 12] := by decide +kernel
    rw [show conductor 2=3 by rfl,e.aut_eq,e.aut_eq,← pow_mul,← pow_mul,
      (primitive_power e.prim (by decide)).mpr (table i j ne hi),pow_add,sixth_neg e.prim]
    rw [show e.ζ^(index j*3)*(-1)-e.ζ^(index j*3) = -(2*e.ζ^(index j*3)) by ring,
        H.V.neg,H.V.ν.map_mul,H.V.z_unit e.prim,add_zero]
    simpa [delta] using congrArg (fun a => WithTop.untopD 0 a) H.V.norm
  · have table : ∀ i j : Label, i≠j → follows 3 1 i j →
        ¬index i*4 ≡ index j*4 [MOD 12] := by decide +kernel
    have diff : (e.aut i e.ζ)^4 ≠ (e.aut j e.ζ)^4 := by
      rw [e.aut_eq,e.aut_eq,← pow_mul,← pow_mul,ne_eq,primitive_power e.prim (by decide)]
      exact table i j ne hi
    rw [show conductor 3=4 by rfl,H.V.root_distance (pi_power (e:=e) j).1
      (pi_power (e:=e) i).1 diff,WithTop.untopD_coe];norm_num [delta,step,ram]

theorem different_eq (i : Label) :
    H.different (e.localPi p) i=(ram p-1:ℕ)*delta p := by
  have c : e.fields.component H.V 1 i = coset p 1 i := by simpa using component_eq H i 0
  have g : (coset p 1 i).card=ram p := by simpa using card_coset H.V.prime 0 i
  rw [Completion.different,c]
  trans ∑ _j ∈ (coset p 1 i).erase i, delta p
  · apply sum_congr rfl
    intro j h
    obtain ⟨n,m⟩ := mem_erase.mp h
    exact inertia_sep H n.symm (coset_mem.mp m)
  rw [sum_const,card_erase_of_mem (coset_mem.mpr (follows_self p i)),g,nsmul_eq_mul]

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
structure Lag where
  label : Label
  s : ℕ
  deriving DecidableEq,Repr

def Lag.power (p : ℕ) (u : Lag) := p^u.s
def Lag.earlier (u : Lag) (i : Label) := 0<u.s ∨ (u.s=0 ∧ rep u.label.1 < rep i.1)

namespace Completion
variable (H : Completion C p v)

def prior (i : Label) (u : Lag) : Prop :=
  u.earlier i ∧ C.pairedAt H.V (u.power p) i u.label

variable {R K : Type} [CommRing R] [Field K]
/-- One integral component in the notation of H §§2.2 and 10.2. The
distinguished slot has lag zero. The maps for other slots act on the
integral component, not on the completion at the distinguished slot.
The decomposition is reduction modulo the uniformizer to a Teichmüller
representative. Its values are related by an exact Frobenius power. -/
structure Orbit (π : E) (i : Label) (P : Slot R K) where
  lift : Lift H.V P
  coeff : lift.Coeff C.L.toSubfield
  low : Lag → P.S →+* K
  gen : Lag → P.S
  elem : P.S
  first : P.θ elem = P.θ (lift.ι (C.σ i π))
  later : ∀ u, H.prior i u → low u elem=P.θ (lift.ι (C.σ u.label π))
  expansion : ∀ X : P.S, ∃ A B : P.S, X=A+elem*B ∧
    ∀ u, H.prior i u → P.θ A=(low u A)^u.power p
  integral : ∀ u, H.prior i u → ∀ X, 0 ≤ P.v (low u X)
  onto : ∀ u, H.prior i u → ∀ y, 0 ≤ P.v y → ∃ X, low u X=y
  ker : ∀ u, H.prior i u → ∀ X, low u X=0 ↔ gen u ∣ X
  shift : ∀ u, H.prior i u → ∀ (a : ℚ) (ha : 0 ≤ a),
    P.v (low u ⟨P.T a,P.bracket a ha⟩)=((a/u.power p:ℚ):WithTop ℚ)
  upper : ∀ u, H.prior i u →
    P.ord (gen u) = ((H.contact π 0 u.s i u.label:ℚ):WithTop ℚ)
  cross : ∀ u, H.prior i u → ∀ w, H.prior i w → u≠w →
    P.v (low u (gen w)) = ((H.contact π u.s w.s u.label w.label:ℚ):WithTop ℚ)

end Completion
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period

variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {π : E} {i : Label} {H : Completion C p v}
namespace Lift
omit [NumberField E]
variable {V : PrimeVal E p} (L : Lift V P)
def view : PrimeVal K p where
  ν := P.v
  prime := V.prime
  norm := by
    have h := (L.natural p).trans V.norm
    rwa [Slot.ord,map_natCast] at h

def eval : E →+* K := P.θ.comp L.ι
@[simp] theorem evaluated (x : E) : L.view.ν (L.eval x) = V.ν x := L.val x

theorem at_eval {a : ℚ} {x : E} : L.view.At a (L.eval x) ↔ V.At a x := by
  unfold PrimeVal.At;rw [L.evaluated]

end Lift

theorem Lag.pos (hp : p.Prime) (u : Lag) : 0 < u.power p := pow_pos hp.pos _

namespace Completion.Orbit
variable (O : H.Orbit π i P)

theorem congruent (h : H.Uniform π) {u : Lag} (hu : H.prior i u) (X : P.S) :
    O.lift.view.At (1/H.e) (P.θ X - (O.low u X)^u.power p) := by
  let W := O.lift.view
  have a : W.At (1/H.e) (P.θ O.elem) := by
    rw [O.first];exact (O.lift.at_eval.mpr (h.2 _).ge)
  have b : W.At (1/H.e) (O.low u O.elem) := by
    rw [O.later u hu];exact (O.lift.at_eval.mpr (h.2 _).ge)
  have integral (x : P.S) : W.At 0 (P.θ x) := by
    rw [PrimeVal.At,WithTop.coe_zero];exact P.integral x x.property
  have low (x : P.S) : W.At 0 (O.low u x) := by
    rw [PrimeVal.At,WithTop.coe_zero];exact O.integral u hu x
  obtain ⟨A,B,e,eq⟩ := O.expansion X
  have h₁ : W.At (1/H.e) (P.θ X-P.θ A) := by
    rw [e,Subring.coe_add,Subring.coe_mul,map_add,map_mul,add_sub_cancel_left]
    exact a.right (integral _)
  have h₂ : W.At (1/H.e) (O.low u A-O.low u X) := by
    rw [e,map_add,map_mul,sub_add_cancel_left]
    exact (b.right (low _)).neg
  rw [eq u hu] at h₁
  have g := h₁.add (W.near_pow (low _) (low _) h₂ (u.power p))
  rwa [sub_add_sub_cancel] at g

theorem low_at {u : Lag} (hu : H.prior i u) (X : P.S) :
    O.lift.view.At 0 (O.low u X) := by
  rw [PrimeVal.At,WithTop.coe_zero];exact O.integral u hu _

theorem high_at (X : P.S) : O.lift.view.At 0 (P.θ X) := by
  rw [PrimeVal.At,WithTop.coe_zero];exact P.integral X X.property

theorem carry (h : H.Uniform π) {u : Lag} (hu : H.prior i u) (X : P.S) {r : ℚ}
    (a : O.lift.view.At r (O.low u X)) :
    P.At (min (1/H.e) (u.power p*r)) X := by
  let w := O.congruent h hu X
  have g := (w.weaken (min_le_left _ (u.power p*r))).add
    ((a.pow (u.power p)).weaken (min_le_right _ _))
  rw [sub_add_cancel] at g
  exact g

theorem multiply_at (u : Lag) {a : ℚ} {X : P.S}
    (h : O.lift.view.At a (O.low u X)) :
    O.lift.view.At (u.power p*a) (O.low u X ^ u.power p) := h.pow _

end Completion.Orbit
end
end ABC3.Twelve

