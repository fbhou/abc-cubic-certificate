import ABC3.SieveGeometry
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


theorem intervals (h : List.Forall₂ Mark.holds xs E) (i m : ℕ) :
    List.Forall₂ Mark.holds (xs.modify i (fun a => {a with h := m})) E ∨
    List.Forall₂ Mark.holds (xs.modify i (fun a => {a with l := m+1})) E := by
  induction h generalizing i with
  | nil => left; rw [List.modify_nil];exact .nil
  | @cons a e xs E ok f ih =>
    cases i with
    | zero =>
      simp only [List.modify_cons,ite_true,List.forall₂_cons, f,and_true]
      obtain ⟨k,d,w,l,u⟩ := ok
      rcases le_or_gt e.m m with h|h
      · left;exact ⟨k,d,w,l,h⟩
      · right;exact ⟨k,d,w,h,u⟩
    | succ i =>
      simp only [List.modify_cons,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.forall₂_cons,
        ok,true_and]
      exact ih i

theorem split_sound (h : s.fits M) (i m : ℕ) : ∃ r∈bisect s i m, r.fits M := by
  obtain ⟨l,u,E,U,p,f,t⟩ := h
  rcases intervals f i m with a|a
  · exact ⟨s.setHigh i m,by simp [bisect],l,u,E,U,p,a,t⟩
  · exact ⟨s.setLow i (m+1),by simp [bisect],l,u,E,U,p,a,t⟩

theorem known_pos (j : Side) (h : a.holds e) : 0<part j e := by
  have u : 0<e.p := by rw [← h.2.1];exact lt_of_lt_of_le (by decide) h.1.1
  unfold part;split <;> positivity

theorem covered_pos (j : Side) (h : List.Forall₂ Mark.holds xs E) : 0<full j E := by
  induction h with
  | nil => simp [full]
  | cons h _ ih => exact Nat.mul_pos (known_pos _ h) ih

theorem slack_at (h : List.Forall₂ Mark.holds xs E) (v : xs[i]?=some a) :
    ∃ e, a.holds e ∧
      (mass xs a.side:ℝ)+(↑(e.m-a.l:ℕ):ℝ)*a.key.lo ≤ height (full a.side E) ∧
      ∀ u, e.m≤u → List.Forall₂ Mark.holds (xs.modify i (fun m => {m with h:=min a.h u})) E := by
  induction h generalizing i with
  | nil => simp at v
  | @cons d e xs E ok f ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at v
      subst d
      obtain ⟨pos,div,sm⟩ := exposure a.side f
      have positive := covered_pos a.side f
      have h₁ := sm.trans (height_grow pos (Nat.le_of_dvd positive div))
      have hp : 0<e.p := by rw [← ok.2.1];exact lt_of_lt_of_le (by decide) ok.1.1
      refine ⟨e,ok,?_,?_⟩
      · change (↑((if a.side=a.side then a.key.lo*a.l else 0)+mass xs a.side):ℝ)+_ ≤
          height (part a.side e * full a.side E)
        rw [ite_eq_left rfl,part,ite_eq_left ok.2.2.1.symm,
          height_mul (pow_pos hp _) positive,height_pow,Nat.cast_add,Nat.cast_mul,
          Nat.cast_sub ok.2.2.2.1]
        linarith only [h₁,mul_le_mul_of_nonneg_left ok.lower (Nat.cast_nonneg (α:=ℝ) e.m)]
      · intro u hu
        rw [List.modify_cons,ite_eq_left rfl]
        exact .cons ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,le_min ok.2.2.2.2 hu⟩ f
    | succ i =>
      rw [List.getElem?_cons_succ] at v
      obtain ⟨w,hw,sl,hf⟩ := ih v
      refine ⟨w,hw,?_,?_⟩
      · have q := exposure a.side (List.Forall₂.cons ok .nil)
        have f₁ : 0<full a.side E := covered_pos a.side f
        have b₁ : 0<part a.side e := known_pos _ ok
        have g := q.2.2.trans (height_grow q.1 (Nat.le_of_dvd (by simpa [full] using b₁ : 0<full a.side [e]) q.2.1))
        change (↑((if d.side=a.side then d.key.lo*d.l else 0)+mass xs a.side):ℝ)+_ ≤
          height (part a.side e * full a.side E)
        simp only [mass,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
          full,List.prod_cons,List.prod_nil,mul_one] at g
        rw [height_mul b₁ f₁,Nat.cast_add]
        linarith only [sl,g]
      · intro u hu
        rw [List.modify_cons,ite_eq_right (by omega),Nat.succ_sub_one]
        exact .cons ok (hf u hu)

theorem clip_sound (h : s.fits M) {s' : State} (c : clip s z i=some s') : s'.fits M := by
  unfold clip at c
  cases v : s.xs[i]? with
  | none => simp [v] at c
  | some a =>
    simp [v] at c
    subst s'
    obtain ⟨l,u,E,U,p,f,w⟩ := h
    obtain ⟨e,he,ha,hb⟩ := slack_at f v
    have a₀ : full a.side E ∣ limb t a.side := by
      rw [← M.product,full_perm _ p,full_add]
      exact dvd_mul_right _ _
    have k := height_grow (covered_pos _ f) (Nat.le_of_dvd (limb_pos t _) a₀)
    have b : (e.m-a.l)*a.key.lo + (mass s.xs a.side+z.minimum a.side)≤s.h := by
      exact_mod_cast (show (↑(e.m-a.l:ℕ):ℝ)*a.key.lo+
        ((mass s.xs a.side:ℝ)+z.minimum a.side)≤s.h by
          linarith only [ha,k,M.low a.side,u])
    refine ⟨l,u,E,U,p,hb _ ?_,w⟩
    have g := (Nat.le_div_iff_mul_le he.1.2.1).mpr
      (show (e.m-a.l)*a.key.lo ≤ s.h-(mass s.xs a.side+z.minimum a.side) by omega)
    omega
end
end ABC3.Sieve
