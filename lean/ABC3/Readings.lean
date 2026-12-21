import ABC3.Slot

/-! A layer is tested on any integral input in the preceding kernels.
The second and third witnesses need not come from the same input column. -/
namespace ABC3.Period
namespace Slot
variable {R K : Type} [CommRing R] [Field K]

def Jet (P : Slot R K) (y : R) (a b c : ℚ) : Prop :=
  ∃ A B C D : R, P.Fil a A ∧ P.Fil b B ∧ P.Fil c C ∧
    y = A + P.η * (B + P.η * (C + P.η * D))

def Read (P : Slot R K) (y : R) (j : ℕ) (α s : ℚ) : Prop :=
  ∃ X Y Z : R, X ∈ P.S ∧ Y ∈ P.S ∧ (0 < j → P.At α Y) ∧
    X + y*Y = P.η^j * Z ∧ P.ord Z = s

variable {P : Slot R K} {x y z : R} {a b c α s t : ℚ}

theorem integral_at (h : x ∈ P.S) : P.At 0 x := (P.fil_zero.mpr h).atLeast

theorem At.congr (h : P.At a x) (e : P.θ x = P.θ y) : P.At a y := by
  unfold At ord at *
  rwa [← e]

theorem At.of_mul (h : P.At a (x*y)) (e : P.ord x = b) : P.At (a-b) y := by
  unfold At at *
  rw [ord_mul,e] at h
  rw [← WithTop.add_le_add_iff_left (WithTop.coe_lt_top b).ne,← WithTop.coe_add,add_sub_cancel]
  exact h

theorem Jet.constant (h : P.Jet y a b c) : P.At a y := by
  obtain ⟨A,B,C,D,e,_,_,rfl⟩ := h
  exact e.atLeast.congr (by simp)

theorem first_read (h : P.Jet y 0 b c) (r : P.Read y 0 α s) : 0 ≤ s := by
  obtain ⟨X,Y,Z,hX,hY,_,e,hz⟩ := r
  rw [pow_zero,one_mul] at e
  have hy := h.constant.mul (integral_at hY)
  rw [add_zero] at hy
  exact ((integral_at hX).add hy).le (by rwa [e])

theorem peel {A B X Y Z : R}
    (e : X + (A+P.η*B)*Y = P.η*Z) (ha : A ∈ P.S)
    (hx : X ∈ P.S) (hy : Y ∈ P.S) :
    ∃ u ∈ P.S, Z = u + B*Y := by
  have hh : P.θ (X+A*Y) = 0 := by
    have e' := congrArg P.θ e
    simpa [map_add, map_mul, P.vanish] using e'
  obtain ⟨u,hu,he⟩ := P.kernel _ (P.S.add_mem hx (P.S.mul_mem ha hy)) hh
  refine ⟨u,hu,P.regular ?_⟩
  dsimp only
  rw [← e,mul_add,← he]; ring

theorem second_read (h : P.Jet y 0 b c) (r : P.Read y 1 α s) : min 0 (b+α) ≤ s := by
  obtain ⟨A,B,C,D,ha,hb,_,rfl⟩ := h
  obtain ⟨X,Y,Z,hX,hY,w,e,hz⟩ := r
  rw [pow_one] at e
  obtain ⟨u,hu,ez⟩ := peel e (P.fil_zero.mp ha) hX hY
  have hc := hb.atLeast.mul (w (by decide))
  have lo := ((integral_at hu).weaken (min_le_left 0 (b+α))).add (hc.weaken (min_le_right 0 _))
  apply At.le _ hz
  exact lo.congr (by rw [ez];simp [map_mul])

private theorem extra {A B X Y Z : R} (e : X + (A+P.η*B)*Y = P.η*Z)
    (ha : A ∈ P.S) (hx : X ∈ P.S) (hy : Y ∈ P.S) (w : P.At α Y)
    (hz : P.ord Z = s) (hs : s < 0) : P.ord B ≠ ⊤ ∧
      ∀ r : ℚ, P.ord B = r → r + α ≤ s := by
  obtain ⟨u,hu,hz'⟩ := peel e ha hx hy
  have eq : P.ord (B*Y) = s := by
    have hlt : P.ord Z < P.ord u := lt_of_eq_of_lt hz
      ((WithTop.coe_lt_coe.mpr hs).trans_le (integral_at hu))
    have he : P.ord (Z-u) = P.ord Z := by
      rw [ord,map_sub]
      exact P.v.map_sub_eq_of_lt_left hlt
    rw [hz',add_sub_cancel_left] at he
    exact he.trans (hz' ▸ hz)
  constructor
  · intro top
    rw [ord_mul,top,WithTop.top_add] at eq
    exact (WithTop.coe_lt_top s).ne eq.symm
  · intro r er
    exact ((show P.At r B from er.ge).mul w).le eq

/-- On the third test a negative second reading forces a correspondingly
deeper second input. This avoids extracting an actual minimum in the S-lattice. -/
theorem forced_depth {A B X Y Z : R} (ha : A ∈ P.S)
    (r : P.Read (A+P.η*B) 1 α s)
    (hx : X ∈ P.S) (hy : Y ∈ P.S) (w : P.At α Y)
    (e : X+(A+P.η*B)*Y = P.η^2*Z) :
    P.At (α - min 0 s) Y := by
  rcases le_or_gt 0 s with hs|hs
  · simpa only [min_eq_left hs,sub_zero] using w
  obtain ⟨X',Y',Z',hx',hy',w',e',hz'⟩ := r
  rw [pow_one] at e'
  obtain ⟨ne,est⟩ := extra e' ha hx' hy' (w' (by decide)) hz' hs
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ne
  have bound := est v hv.symm
  rw [pow_two,mul_assoc] at e
  obtain ⟨u,hu,ez⟩ := peel e ha hx hy
  have hu' : P.At 0 (B*Y) := by
    have h := congrArg P.θ ez
    simp only [map_mul,P.vanish,zero_mul,map_add] at h
    apply (integral_at (P.S.neg_mem hu)).congr
    rw [map_neg,map_mul]
    exact neg_eq_of_add_eq_zero_right h.symm
  rw [min_eq_right hs.le]
  exact (hu'.of_mul hv.symm).weaken (by linarith)


private theorem third_quotient {u B C D Y Z : R} {β : ℚ}
    (e : P.η*Z = u + (B + P.η*(C+P.η*D))*Y)
    (hu : u ∈ P.S) (hb : P.Fil b B) (hc : P.Fil c C) (hy : Y ∈ P.S)
    (dy : P.At β Y) (hβ : 0 ≤ β) : P.At (min 0 (min b (c+β))) Z := by
  obtain ⟨y,z,h1,h2,e'⟩ := dy.split hy hβ
  have vanish : P.θ (u+B*y)=0 := by
    have E := congrArg P.θ e
    rw [e'] at E
    simpa [P.vanish] using E.symm
  let m := min 0 (min b (c+β))
  have hm : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have bound := ((P.fil_zero.mpr hu).weaken (min_le_left 0 (min b (c+β)))).add
    ((hb.mul h1).weaken (by linarith : m ≤ b+β))
  obtain ⟨w,hw,eq⟩ := bound.divide vanish
  have E : Z = w + B*z + (C+P.η*D)*Y := by
    apply P.regular
    dsimp only
    rw [e,e']
    linear_combination eq
  have a := hw.add ((hb.right h2).weaken hm)
  have y' : P.At (c+β) ((C+P.η*D)*Y) := (hc.atLeast.mul dy).congr (by simp [map_mul])
  rw [E]
  exact a.atLeast.add (y'.weaken ((min_le_right _ _).trans (min_le_right _ _)))

theorem third_read (h : P.Jet y 0 b c) (ha : 0 ≤ α)
    (r : P.Read y 1 α s) (q : P.Read y 2 α t) :
    min (min 0 b) (min (2*b+α) (c+α)) ≤ s+t := by
  have h1 := second_read h r
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := h
  obtain ⟨X,Y,Z,hx,hy,h₀,e,hz⟩ := q
  have hY := forced_depth (P.fil_zero.mp hA) r hx hy (h₀ (by decide)) e
  have hβ : 0 ≤ α-min 0 s := sub_nonneg.mpr ((min_le_left _ _).trans ha)
  rw [pow_two,mul_assoc] at e
  obtain ⟨u,hu,he⟩ := peel e (P.fil_zero.mp hA) hx hy
  have h2 := (third_quotient he hu hB hC hy hY hβ).le hz
  have h3 := min_le_left 0 s
  have h4 := min_le_right 0 s
  rcases min_le_iff.mp h1 with h1|h1 <;>
    rcases min_le_iff.mp h2 with h2|h2
  · exact le_trans ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  · rcases min_le_iff.mp h2 with h2|h2
    · exact le_trans ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    · exact le_trans ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  · exact le_trans ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  · rcases min_le_iff.mp h2 with h2|h2
    · exact le_trans ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    · exact le_trans ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)

end Slot
end ABC3.Period


