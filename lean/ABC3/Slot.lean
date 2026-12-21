import ABC3.Valued

/-! The component in §10.2 of the spectral input, inside the inverse limit of the layer rings.
All indices are in the rational value group, normalized by v(p)=1. -/
namespace ABC3.Period

structure Slot (R K : Type) [CommRing R] [Field K] where
  S : Subring R
  θ : R →+* K
  v : AddValuation K (WithTop ℚ)
  η : R
  T : ℚ → R
  regular : IsLeftRegular η
  uniform : η ∈ S
  vanish : θ η = 0
  kernel : ∀ b ∈ S, θ b = 0 → ∃ c ∈ S, b = η * c
  integral : ∀ b ∈ S, 0 ≤ v (θ b)
  onto : ∀ y : K, 0 ≤ v y → ∃ c ∈ S, θ c = y
  bracket : ∀ s, 0 ≤ s → T s ∈ S
  Tzero : T 0 = 1
  Tadd : ∀ s t, T (s+t) = T s * T t
  shift : ∀ s, v (θ (T s)) = s

namespace Slot
variable {R K : Type} [CommRing R] [Field K] (P : Slot R K)

def ord (x : R) := P.v (P.θ x)
def Fil (r : ℚ) (x : R) : Prop := ∃ c ∈ P.S, x = P.T r * c
def At (r : ℚ) (x : R) : Prop := (r : WithTop ℚ) ≤ P.ord x

@[simp] theorem ord_zero : P.ord 0 = ⊤ := by simp [ord, P.v.map_zero]
@[simp] theorem ord_one : P.ord 1 = 0 := by simp [ord, P.v.map_one]
@[simp] theorem ord_eta : P.ord P.η = ⊤ := by simp [ord,P.vanish,P.v.map_zero]
@[simp] theorem ord_bracket (q : ℚ) : P.ord (P.T q) = q := P.shift q
theorem ord_mul (x y : R) : P.ord (x*y) = P.ord x + P.ord y := by
  rw [ord,map_mul,P.v.map_mul]; rfl
@[simp] theorem ord_neg (x : R) : P.ord (-x) = P.ord x := by simp [ord,P.v.map_neg]
@[simp] theorem eval_add_eta (x y : R) : P.θ (x+P.η*y) = P.θ x := by simp [P.vanish]
@[simp] theorem eval_add_eta' (x y : R) : P.θ (P.η*y+x) = P.θ x := by simp [P.vanish]

theorem Tcancel (s : ℚ) (x : R) : P.T s * (P.T (-s) * x) = x := by
  rw [← mul_assoc,← P.Tadd,add_neg_cancel,P.Tzero,one_mul]

@[simp] theorem fil_zero {x : R} : P.Fil 0 x ↔ x ∈ P.S := by
  simp [Fil,P.Tzero]

theorem fil_bracket (s : ℚ) : P.Fil s (P.T s) := ⟨1,P.S.one_mem,(mul_one _).symm⟩

theorem fil_vanish (s : ℚ) : P.Fil s 0 := ⟨0,P.S.zero_mem,(mul_zero _).symm⟩

theorem fil_eta : P.Fil 0 P.η := P.fil_zero.mpr P.uniform

variable {P} {r s : ℚ} {x y : R}

theorem Fil.weaken (h : P.Fil s x) (le : r ≤ s) : P.Fil r x := by
  obtain ⟨c,hc,eq⟩ := h
  refine ⟨P.T (s-r)*c, P.S.mul_mem (P.bracket _ (sub_nonneg.mpr le)) hc,?_⟩
  rw [eq,← mul_assoc,← P.Tadd,add_sub_cancel]

theorem Fil.mem (h : P.Fil s x) (hs : 0 ≤ s) : x ∈ P.S := P.fil_zero.mp (h.weaken hs)

theorem Fil.add (a : P.Fil r x) (b : P.Fil r y) : P.Fil r (x+y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨w,hw,rfl⟩ := b
  exact ⟨_,P.S.add_mem hu hw,(mul_add _ _ _).symm⟩

theorem Fil.neg (a : P.Fil r x) : P.Fil r (-x) := by
  obtain ⟨u,hu,rfl⟩ := a
  exact ⟨_,P.S.neg_mem hu,(mul_neg _ _).symm⟩

theorem Fil.sub (a : P.Fil r x) (b : P.Fil r y) : P.Fil r (x-y) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem Fil.mul (a : P.Fil r x) (b : P.Fil s y) : P.Fil (r+s) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨w,hw,rfl⟩ := b
  exact ⟨_,P.S.mul_mem hu hw,by rw [P.Tadd]; ring⟩

theorem Fil.right (a : P.Fil r x) (b : y ∈ P.S) : P.Fil r (x*y) := by
  simpa using a.mul (P.fil_zero.mpr b)

theorem Fil.left (b : P.Fil r y) (a : x ∈ P.S) : P.Fil r (x*y) := by
  rw [mul_comm]; exact b.right a

theorem Fil.atLeast (h : P.Fil s x) : P.At s x := by
  obtain ⟨u,hu,rfl⟩ := h
  unfold At
  rw [ord_mul,ord_bracket]
  exact le_add_of_nonneg_right (P.integral _ hu)

theorem Fil.divide (h : P.Fil s x) (zero : P.θ x = 0) :
    ∃ y, P.Fil s y ∧ x = P.η*y := by
  obtain ⟨u,hu,rfl⟩ := h
  have ht : P.θ (P.T s) ≠ 0 := by
    intro z
    have E := P.shift s
    rw [z,P.v.map_zero] at E
    exact (WithTop.coe_lt_top s).ne E.symm
  rw [map_mul] at zero
  obtain ⟨y,hy,ey⟩ := P.kernel u hu ((mul_eq_zero.mp zero).resolve_left ht)
  refine ⟨P.T s*y,(P.fil_bracket s).right hy,?_⟩
  rw [ey]; ring

theorem At.weaken (h : P.At s x) (le : r ≤ s) : P.At r x :=
  le_trans (WithTop.coe_le_coe.mpr le) h

theorem At.add (a : P.At s x) (b : P.At s y) : P.At s (x+y) := by
  unfold At ord
  rw [map_add]
  exact P.v.map_le_add a b

theorem At.sub (a : P.At s x) (b : P.At s y) : P.At s (x-y) := by
  unfold At ord
  rw [map_sub]
  exact P.v.map_le_sub a b

theorem At.mul (a : P.At r x) (b : P.At s y) : P.At (r+s) (x*y) := by
  unfold At
  rw [ord_mul,WithTop.coe_add]
  exact add_le_add a b

theorem At.le {t : ℚ} (a : P.At r x) (e : P.ord x = t) : r ≤ t :=
  WithTop.coe_le_coe.mp (e ▸ (show (r:WithTop ℚ) ≤ P.ord x from a))

theorem At.lift (a : P.At s x) : ∃ y, P.Fil s y ∧ P.θ y = P.θ x := by
  have h := (P.fil_bracket (-s)).atLeast.mul a
  rw [neg_add_cancel] at h
  obtain ⟨c,hc,e⟩ := P.onto _ (show (0:WithTop ℚ) ≤ P.ord (P.T (-s) * x) by simpa only [At, WithTop.coe_zero] using h)
  refine ⟨P.T s * c, (P.fil_bracket s).right hc,?_⟩
  rw [map_mul, e,← map_mul,Tcancel]

theorem At.split (a : P.At s x) (mem : x ∈ P.S) (hs : 0 ≤ s) :
    ∃ y z, P.Fil s y ∧ z ∈ P.S ∧ x = y + P.η*z := by
  obtain ⟨y,hy,e⟩ := a.lift
  obtain ⟨z,hz,eq⟩ := P.kernel _ (P.S.sub_mem mem (hy.mem hs)) (by rw [map_sub,e,sub_self])
  exact ⟨y,z,hy,hz,by rw [← eq];ring⟩

end Slot
end ABC3.Period

