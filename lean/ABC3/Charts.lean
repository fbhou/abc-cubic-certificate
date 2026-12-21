import ABC3.Readings
namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {f g y X Y Z u w : R} {a b c α r s t : ℚ} {j : ℕ}

/-- Kernel condition in the limit of the truncated rings of the slot. -/
def Full (P : Slot R K) := ∀ x : R, P.θ x = 0 → P.η ∣ x

theorem Full.dvd {x : R} (h : P.Full) (e : P.θ x = 0) : P.η ∣ x := h x e

theorem theta_ne (e : P.ord f = s) : P.θ f ≠ 0 := by
  intro z
  unfold ord at e
  rw [z,P.v.map_zero] at e
  exact (WithTop.coe_lt_top s).ne e.symm

theorem eta_regular (P : Slot R K) (j : ℕ) : IsLeftRegular (P.η^j) := by
  induction j with
  | zero => rw [pow_zero];exact fun a b h => by simpa using h
  | succ j ih =>
    rw [pow_succ']
    intro a b h
    change P.η * P.η^j * a = P.η * P.η^j * b at h
    rw [mul_assoc,mul_assoc] at h
    exact ih (P.regular h)

theorem Full.cancel (h : P.Full) (hf : P.θ f ≠ 0) (d : P.η^j ∣ f*g) : P.η^j ∣ g := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    obtain ⟨x,e⟩ := d
    rw [pow_succ',mul_assoc] at e
    have hfg := congrArg P.θ e
    simp only [map_mul,P.vanish,zero_mul] at hfg
    obtain ⟨y,rfl⟩ := h.dvd ((mul_eq_zero.mp hfg).resolve_left hf)
    have e' : f*y = P.η^j*x := P.regular (by dsimp only;rw [mul_left_comm, e])
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨x,e'⟩)

def Entry (P : Slot R K) (f g X Y : R) (j : ℕ) (r : ℚ) : Prop :=
  X ∈ P.S ∧ Y ∈ P.S ∧ ∃ Z, f*X + g*Y = P.η^j * Z ∧ P.ord Z = r

theorem Entry.symm (e : P.Entry f g X Y j r) : P.Entry g f Y X j r := by
  obtain ⟨hx,hy,z,hz,v⟩ := e
  exact ⟨hy,hx,z,(add_comm _ _).trans hz,v⟩

theorem Entry.zero (e : P.Entry f g X Y j r) (hj : 0 < j) :
    P.θ (f*X + g*Y) = 0 := by
  obtain ⟨_,_,z,hz,_⟩ := e
  rw [hz,map_mul,map_pow,P.vanish,zero_pow hj.ne',zero_mul]

theorem Entry.first (e : P.Entry f g X Y 0 r) (hf : P.At a (f*X)) (hg : P.At b (g*Y)) :
    min a b ≤ r := by
  obtain ⟨_,_,z,hz,v⟩ := e
  rw [pow_zero,one_mul] at hz
  exact ((hf.weaken (min_le_left _ b)).add (hg.weaken (min_le_right a _))).le (hz.symm ▸ v)

theorem Entry.normalize (h : P.Full) (hf : P.ord f = s)
    (eq : P.η^3 ∣ g-f*y) (e : P.Entry f g X Y j r) (hj : j < 3)
    (extra : 0 < j → P.At α Y) : P.Read y j α (r-s) := by
  obtain ⟨hx,hy,z,hz,v⟩ := e
  obtain ⟨A,hA⟩ := eq
  have hg : g = f*y+P.η^3*A := by rw [← hA];ring
  have he : f * (X+y*Y) = P.η^j * (z-P.η^(3-j)*A*Y) := by
    rw [mul_sub,← hz,hg,← mul_assoc (P.η^j),← mul_assoc (P.η^j),← pow_add,
      Nat.add_sub_cancel' hj.le]
    ring
  obtain ⟨B,hB⟩ := h.cancel (theta_ne hf) (show P.η^j ∣ f*(X+y*Y) from ⟨_,he⟩)
  refine ⟨X,Y,B,hx,hy,extra,hB,?_⟩
  rw [hB,mul_left_comm] at he
  have hu := P.eta_regular j he
  change f*B = z-P.η^(3-j)*A*Y at hu
  have hv : P.ord (f*B) = r := by
    rw [hu,ord,map_sub,map_mul,map_mul,map_pow,P.vanish,
      zero_pow (by omega : 3-j ≠ 0),zero_mul,zero_mul,sub_zero]
    exact v
  rw [ord_mul,hf] at hv
  apply le_antisymm <;> apply (WithTop.add_le_add_iff_left (WithTop.coe_lt_top s).ne).mp
  all_goals rw [hv,← WithTop.coe_add,add_sub_cancel]

theorem Jet.scale (h : P.Jet y a b c) (x : ℚ) :
    P.Jet (P.T x * y) (a+x) (b+x) (c+x) := by
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := h
  exact ⟨_,_,_,D*P.T x,hA.mul (P.fil_bracket x),hB.mul (P.fil_bracket x),
    hC.mul (P.fil_bracket x),by ring⟩

theorem Jet.weaken (h : P.Jet y a b c) {a' b' c' : ℚ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) : P.Jet y a' b' c' := by
  obtain ⟨A,B,C,D,hA,hB,hC,e⟩ := h
  exact ⟨_,_,_,D,hA.weaken ha,hB.weaken hb,hC.weaken hc,e⟩

end ABC3.Period.Slot

