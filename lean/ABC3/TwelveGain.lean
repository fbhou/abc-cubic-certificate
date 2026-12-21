import ABC3.TwelveGather

namespace ABC3.Twelve.FiniteCost
theorem contact_eq {p : ℕ} (h : special p) : fix (gap p)=delta p := by
  rcases h with rfl|rfl <;> norm_num [fix,gap,delta,step,ram]
end ABC3.Twelve.FiniteCost
namespace ABC3.Twelve.FiniteCost

variable {M : Anchor} {b : Band} {c : Charge} {l u : ℕ} {s : Slice} {z : ℚ}

/-- The first reading is the minimum of affine bounds on two columns.
Each of the two finite families remains affine on an entire piece. -/
theorem lead_X (M : Anchor) (b : Band) (c : Charge) (s : Slice) (n : ℕ) :
    let g := unpack (lead M b c s n)
    let a := fix c.first
    let x := unpack (M.half n)
    g ≤ a+x+s.xs.length*fix M.d ∧
    ∀ u∈s.xs, g ≤ a-x+(ratio M.p u)*(fix M.t-((s.xs.length-1:ℕ):ℚ)*fix (gap M.p)) := by
  have f := unpack_mono (min_le_left _ _ :
    lead M b c s n ≤ (c.first:ℤ)*2400+M.half n+depthX M s.xs n)
  rw [unpack_add,unpack_add,unpack60] at f
  unfold depthX at f
  dsimp only at f ⊢
  have g := least_le (s.xs.length*M.cost)
    (fun u => (ratio M.p u:ℤ)*(M.depth-((s.xs.length-1:ℕ):ℤ)*M.cross)-2*M.half n) s.xs
  constructor
  · have q := unpack_mono g.1
    rw [unpack_nat,Anchor.cost,unpack60] at q
    exact f.trans (add_le_add le_rfl q)
  intro u hu
  have q := unpack_mono (g.2 u hu)
  rw [unpack_sub,unpack_nat,unpack_sub,unpack_nat,Anchor.cross,Anchor.depth,
    unpack60,unpack60,unpack_twice] at q
  exact f.trans ((add_le_add le_rfl q).trans_eq (by ring))

theorem lead_Y (M : Anchor) (b : Band) (c : Charge) (s : Slice) (n : ℕ) :
    let g := unpack (lead M b c s n)
    let a := b.width*fix M.t+fix c.extra
    let x := unpack (M.half n)
    g ≤ a-x+s.ys.length*fix M.d ∧
    ∀ u∈s.ys, g ≤ a+x-(ratio M.p u)*(fix M.t+((s.ys.length-1:ℕ):ℚ)*fix (gap M.p)) := by
  have f := unpack_mono (min_le_right _ _ :
    lead M b c s n ≤ (b.width:ℤ)*M.depth+(c.extra:ℤ)*2400-M.half n+depthY M s.ys n)
  rw [unpack_add,unpack_sub,unpack_add,unpack_nat,unpack60] at f
  unfold depthY at f
  dsimp only at f ⊢
  have g := least_le (s.ys.length*M.cost)
    (fun u => 2*M.half n-(ratio M.p u:ℤ)*(M.depth+((s.ys.length-1:ℕ):ℤ)*M.cross)) s.ys
  have dt : unpack M.depth=fix M.t := unpack60 _
  rw [dt] at f
  constructor
  · have q := unpack_mono g.1
    rw [unpack_nat,Anchor.cost,unpack60] at q
    exact f.trans (add_le_add le_rfl q)
  intro u hu
  have q := unpack_mono (g.2 u hu)
  rw [unpack_sub,unpack_twice,unpack_nat,unpack_add,unpack_nat,Anchor.cross,unpack60,dt] at q
  exact f.trans ((add_le_add le_rfl q).trans_eq (by ring))

theorem admissible_spec (h : admissible M b l s) :
    (l<s.h ∧ s.xs.Nodup ∧ s.ys.Nodup) ∧
    (∀ u∈s.xs, prior M b.j l s.h u ∧
      (b.width ≤ ratio M.p u ∨ s.h ≤ 6*M.den*ratio M.p u)) ∧
    (∀ u∈s.ys, prior M b.j l s.h u ∧
      (ratio M.p u ≤ b.width ∨ 6*M.den*ratio M.p u ≤ l)) ∧ center M b l s := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem push_X (h : admissible M b l s) (_u₀ : l ≤ z*M.den) (u₁ : z*M.den < s.h)
    (v : u∈s.xs) : hat b z+z/12 ≤ (ratio M.p u:ℚ) := by
  rcases ((admissible_spec h).2.1 _ v).2 with a|a
  · unfold hat
    linarith only [min_le_right (z/12) ((b.width:ℚ)-z/12), (Nat.cast_le (α:=ℚ)).mpr a]
  have e := u₁.le.trans ((Nat.cast_le (α:=ℚ)).mpr a)
  push_cast at e
  have g := le_of_mul_le_mul_right
    (show z*M.den≤6*(ratio M.p u:ℚ)*M.den by linarith only [e])
    (show 0<(M.den:ℚ) by exact_mod_cast den_pos M)
  unfold hat
  linarith only [min_le_left (z/12) ((b.width:ℚ)-z/12),g]

theorem push_Y (h : admissible M b l s) (u₀ : l ≤ z*M.den) (_u₁ : z*M.den < s.h)
    (v : u∈s.ys) : hat b z+(ratio M.p u:ℚ) ≤ b.width+z/12 := by
  rcases ((admissible_spec h).2.2.1 _ v).2 with a|a
  · unfold hat
    linarith only [min_le_left (z/12) ((b.width:ℚ)-z/12), (Nat.cast_le (α:=ℚ)).mpr a]
  have e := ((Nat.cast_le (α:=ℚ)).mpr a).trans u₀
  push_cast at e
  have g := le_of_mul_le_mul_right
    (show 6*(ratio M.p u:ℚ)*M.den≤z*M.den by linarith only [e])
    (show 0<(M.den:ℚ) by exact_mod_cast den_pos M)
  unfold hat
  linarith only [min_le_right (z/12) ((b.width:ℚ)-z/12),g]

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
variable {p l : ℕ} {b : Band} {s : Slice} {M : Anchor} {z a : ℚ}

def first (M : Anchor) (b : Band) (c : Charge) (l : ℕ) (s : Slice) (z a : ℚ) :=
  chord M l s.h z (lead M b c s) + a*hat b z

theorem x_budget (h : admissible M b l s) (u₀ : l ≤ z*M.den) (u₁ : z*M.den < s.h)
    (ha : 0≤a) (c : Charge) :
    let x := z*(fix M.w+a)/6
    let v := first M b c l s z a-(x/2+fix c.first)
    v ≤ s.xs.length*fix M.d ∧
    ∀ u∈s.xs, v ≤ (ratio M.p u)*(fix M.t+a-((s.xs.length-1:ℕ):ℚ)*fix (gap M.p))-x := by
  have A := (admissible_spec h).1.1
  dsimp only [first]
  constructor
  · have b₀ := chord_le (f:=lead M b c s) A u₀ u₁.le (fix c.first+s.xs.length*fix M.d) 1
      (fun n => by linarith only [(lead_X M b c s n).1])
    have k : hat b z≤z/12 := min_le_left _ _
    linarith only [b₀,mul_le_mul_of_nonneg_left k ha]
  intro u hu
  have b₀ := chord_le (f:=lead M b c s) A u₀ u₁.le
    (fix c.first+(ratio M.p u)*(fix M.t-((s.xs.length-1:ℕ):ℚ)*fix (gap M.p))) (-1)
    (fun n => by linarith only [(lead_X M b c s n).2 u hu])
  linarith only [b₀,mul_le_mul_of_nonneg_left (push_X h u₀ u₁ hu) ha]

theorem y_budget (h : admissible M b l s) (u₀ : l ≤ z*M.den) (u₁ : z*M.den < s.h)
    (ha : 0≤a) (c : Charge) :
    let x := z*(fix M.w+a)/6
    let v := first M b c l s z a- (-(x/2)+(b.width*(fix M.t+a)+fix c.extra))
    v ≤ s.ys.length*fix M.d ∧
    ∀ u∈s.ys, v ≤ x-(ratio M.p u)*(fix M.t+a+((s.ys.length-1:ℕ):ℚ)*fix (gap M.p)) := by
  have A := (admissible_spec h).1.1
  dsimp only [first]
  constructor
  · have b₀ := chord_le (f:=lead M b c s) A u₀ u₁.le
      (b.width*fix M.t+fix c.extra+s.ys.length*fix M.d) (-1)
      (fun n => by linarith only [(lead_Y M b c s n).1])
    have k : hat b z≤b.width-z/12 := min_le_right _ _
    linarith only [b₀,mul_le_mul_of_nonneg_left k ha]
  intro u hu
  have b₀ := chord_le (f:=lead M b c s) A u₀ u₁.le
    (b.width*fix M.t+fix c.extra-(ratio M.p u)*(fix M.t+((s.ys.length-1:ℕ):ℚ)*fix (gap M.p))) 1
    (fun n => by linarith only [(lead_Y M b c s n).2 u hu])
  linarith only [b₀,mul_le_mul_of_nonneg_left (push_Y h u₀ u₁ hu) ha]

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

variable {b : Band} {s : Slice} {a : ℚ} {c : Charge}
  {r : ℕ → ℚ}

theorem Anchor.first_le {O : W.Orbit (e.localPi p) (b.toStrip.label sg) P}
    (sp : special p) (hp : M.p=p) (hd : fix M.d=step p)
    (h : admissible M b l s) (u₀ : l ≤ z*M.den) (u₁ : z*M.den < s.h)
    (p₀ : 0<fix M.t) (ha : 0≤a) (hk : b.toStrip∈B.all) (hz : b.toStrip.inside z)
    (val : W.V.ν (x-1)=(↑(fix M.t+a):WithTop ℚ))
    (read : alignedRead O B true inv x z (z*(fix M.w+a)/6) b.toStrip r)
    (ha0 : W.V.At (fix c.first) (splitRow true (sg ^^ inv) b.j b.i x).1)
    (hb0 : W.V.At (b.width*(fix M.t+a)+fix c.extra)
      (splitRow true (sg ^^ inv) b.j b.i x).2) :
    first M b c l s z a ≤ r 0 := by
  have u := strip_pos hk hz
  have pos : 0 ≤ z*(fix M.w+a)/6 :=
    div_nonneg (mul_nonneg u.le (add_nonneg (fix_nn _) ha)) (by norm_num)
  have high := add_pos_of_pos_of_nonneg p₀ ha
  obtain ⟨X,Y,col,entry⟩ := read 0 (strip_normal hk).1
  have d := admissible_spec h
  have xlim := x_budget h u₀ u₁ ha c
  have ylim := y_budget h u₀ u₁ ha c
  dsimp only at xlim ylim
  rw [hp,hd,contact_eq sp] at xlim ylim
  have vX := collect_x (X:=⟨X,entry.1⟩) (Y:=⟨Y,entry.2.1⟩) hp sp hk pos val high
    d.1.2.1 (fun i hi => (d.2.1 i hi).1) u₀ u₁ col xlim.1 xlim.2
  have vY := collect_y (X:=⟨X,entry.1⟩) (Y:=⟨Y,entry.2.1⟩) hp sp hk pos val high
    d.1.2.2 (fun i hi => (d.2.2.1 i hi).1) u₀ u₁ col ylim.1 ylim.2
  have m := ((P.fil_bracket (z*(fix M.w+a)/6/2)).atLeast.mul (O.lift.at_iff.mpr ha0)).mul vX
  have n := ((P.fil_bracket (-(z*(fix M.w+a)/6/2))).atLeast.mul (O.lift.at_iff.mpr hb0)).mul vY
  rw [add_sub_cancel] at m n
  exact (min_self _).symm.le.trans (entry.first m n)

end
end ABC3.Twelve.FiniteCost

