import ABC3.SieveCuts
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


theorem remaining (h : s.fits M)
    (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds s.xs E)
    (mem : e∈U) (l : q≤e.m) :
    3*((roots s.xs:ℝ)+height e.p)≤s.h ∧
    (mass s.xs e.side:ℝ)+z.minimum e.side+q*height e.p ≤ height t.c := by
  refine ⟨(fresh_root p f mem).trans h.2.1,?_⟩
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l)
    (height_nonneg (fresh_valid p mem).1.pos)
  linarith only [c,fresh_mass p f mem,M.low e.side]

theorem extra_lower (v : d.valid r) (q₀ : s.r≤d.r)
    (p : M.atoms.Perm (E++U)) (w : ∀ e∈U, s.unmarked e)
    (mem : e∈U) (l : q≤e.m) (large : 5≤e.p) :
    (d.minAt r e.side 5 q s.r:ℝ)*height e.p ≤ (U.map (payment d r)).sum := by
  rw [((List.perm_cons_erase mem).map _).sum_eq,List.map_cons,List.sum_cons]
  apply le_add_of_le_of_nonneg
  · rw [payment,d.credit r e.side (by omega : e.p≠2) (by omega : e.p≠3)]
    simp only [Ticket.base,show e.p≠2 by omega,show e.p≠3 by omega,ite_false,sub_zero]
    exact mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr (d.floor_le r _ _ l (w _ mem).1)) (height_nonneg (by omega))
  · apply List.sum_nonneg
    intro _ h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    have g := List.mem_of_mem_erase m
    exact payment_nonneg v (fresh_valid p g) ((w _ g).1.trans q₀)

theorem after_line (ok : P.good) (h : s.fits M) (u : useLine P s n)
    (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds s.xs E)
    (w : ∀ e∈U, s.unmarked e) (mem : e∈U) (l : q≤e.m) (large : 5≤e.p) :
    ((fetch P z s n).slope:ℝ)*height t.c + moreCost P s n q e.side*height e.p ≤
      (fetch P z s n).cap := by
  obtain ⟨i,a,_⟩ := used u
  let d := P.data (index n)
  have b := basic_line ok i p f (extra_lower (d:=d) (r:=P.rows d.id) (ok _ i) a p w mem l large)
  let x := if e.side=Side.a then (q:ℝ)*height e.p else 0
  have k : (mass s.xs .a:ℝ)+x ≤ height t.a := by
    dsimp only [x]
    split
    next e₀ =>
      have m := fresh_mass p f mem
      rw [e₀] at m
      apply le_trans _ m
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast l)
        (height_nonneg (by omega)))
    next => rw [add_zero];exact h.mass_bound .a
  have c := project u M k b
  dsimp only [x,d] at c
  simp only [moreCost,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs at c ⊢ <;> push_cast <;> first | linarith only [c] | tauto

theorem cutoff_sound (ok : P.good) (h : s.fits M) (ag : g.accurate)
    (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds s.xs E)
    (w : ∀ e∈U, s.unmarked e) (mem : e∈U) (l : q≤e.m) (k : s.stage≤q)
    (a : cutoff P z s q e.side g n) : e.p<g.p := by
  simp only [cutoff,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a
  by_contra! ge
  obtain ⟨l0,a⟩ := a
  have gl := ag.2.2.1.trans (height_grow (by omega) ge)
  obtain ⟨r,v⟩ := remaining h p f mem l
  have y := mul_le_mul_of_nonneg_left gl (Nat.cast_nonneg (α:=ℝ) q)
  have t1 : (floorAfter z s q e.side g:ℝ) ≤ height t.c := by
    rw [floorAfter];push_cast;linarith only [y,v]
  rcases a with (⟨b,c⟩ | cost | cost) | ⟨u,w₀,cl⟩
  · exact ((w _ mem).2 b (k.trans l)).not_ge (c.trans ge)
  · have x : (s.h:ℝ)<3*((roots s.xs:ℝ)+g.lo) := by exact_mod_cast cost
    linarith only [gl,x,r]
  · exact cost.not_ge (by exact_mod_cast t1.trans h.2.1)
  · have b := after_line ok h u p f w mem l (l0.trans ge)
    have bb : (↑(max s.l (floorAfter z s q e.side g)):ℝ)≤height t.c := by
      rw [Nat.cast_max];exact max_le h.1 t1
    have t2 := mul_le_mul_of_nonneg_left gl (Int.cast_nonneg (R:=ℝ) w₀)
    apply cl.not_ge
    apply (Int.cast_le (R:=ℝ)).mp
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact (add_le_add (down_le _ bb h.2.1) t2).trans b

end
end ABC3.Sieve
