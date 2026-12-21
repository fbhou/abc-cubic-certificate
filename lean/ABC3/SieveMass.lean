import ABC3.SieveModel
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}

theorem Mark.holds.lower (h : a.holds e) : (a.key.lo:ℝ) ≤ height e.p :=
  h.2.1 ▸ h.1.2.2.1

theorem Mark.holds.upper (h : a.holds e) : height e.p ≤ a.key.hi :=
  h.2.1 ▸ h.1.2.2.2

theorem full_perm (j : Side) (a : E.Perm U) : full j E=full j U := (a.map _).prod_eq
theorem full_add (j : Side) (E U : List Atom) : full j (E++U)=full j E*full j U :=
  by rw [full,List.map_append,List.prod_append];rfl

theorem part_dvd (j : Side) (h : e∈U) : part j e ∣ full j U := by
  rw [full_perm j (List.perm_cons_erase h)]
  simp [full]

theorem part_pos (j : Side) (h : e.valid) : 0<part j e := by
  unfold part
  split
  · exact pow_pos h.1.pos _
  · exact Nat.one_pos

theorem full_pos (j : Side) (h : ∀ e∈U, e.valid) : 0<full j U := by
  apply List.prod_pos
  intro _ ht
  obtain ⟨e,q,rfl⟩ := List.mem_map.mp ht
  exact part_pos j (h e q)

theorem Model.rad (M : Model t P z) : 3*height t.R≤height t.c := by
  have g := mul_le_mul_of_nonneg_left (Triple.cubic_bad.mp M.bad) (Nat.cast_nonneg (α:=ℝ) scale)
  unfold height;linarith only [g]

theorem exposure (j : Side) (h : List.Forall₂ Mark.holds xs E) :
    0<divisor xs j ∧ divisor xs j ∣ full j E ∧ (mass xs j:ℝ)≤height (divisor xs j) := by
  induction h with
  | nil => simp [divisor,full,mass]
  | @cons a e xs E h _ ih =>
    obtain ⟨hk,eq,who,lo,hi⟩ := h
    have hp : 0<a.key.p := by have := hk.1;omega
    simp only [divisor,full,mass,List.map_cons,List.prod_cons,List.sum_cons]
    change 0 < (if a.side=j then a.key.p^a.l else 1)*divisor xs j ∧
      _*divisor xs j ∣ part j e*full j E ∧
      (↑((if a.side=j then a.key.lo*a.l else 0)+mass xs j):ℝ) ≤
        height ((if a.side=j then a.key.p^a.l else 1)*divisor xs j)
    rw [part,← eq,← who]
    by_cases k : a.side=j
    · rw [ite_eq_left k,ite_eq_left k,ite_eq_left k]
      refine ⟨Nat.mul_pos (pow_pos hp _) ih.1,
        Nat.mul_dvd_mul (pow_dvd_pow _ lo) ih.2.1,?_⟩
      rw [Nat.cast_add,Nat.cast_mul,height_mul (pow_pos hp _) ih.1,height_pow,mul_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left hk.2.2.1 (by positivity)) ih.2.2
    · simp [k,ih]

theorem spent (h : List.Forall₂ Mark.holds xs E) :
    (roots xs:ℝ)≤(E.map fun e => height e.p).sum := by
  induction h with
  | nil => simp [roots]
  | cons h _ ih =>
    simp only [roots,List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add h.lower ih

theorem State.fits.divides (h : s.fits M) (j : Side) :
    divisor s.xs j ∣ limb t j ∧ 0<divisor s.xs j ∧
      (mass s.xs j:ℝ)≤height (divisor s.xs j) := by
  obtain ⟨_,_,E,U,p,f,_⟩ := h
  obtain ⟨pos,hd,l⟩ := exposure j f
  rw [← M.product,full_perm _ p,full_add]
  exact ⟨dvd_mul_of_dvd_left hd _,pos,l⟩

theorem State.fits.mass_bound (h : s.fits M) (j : Side) :
    (mass s.xs j:ℝ)≤height (limb t j) :=
  (h.divides j).2.2.trans (height_grow (h.divides j).2.1 (Nat.le_of_dvd (limb_pos t j) (h.divides j).1))

theorem rad_left (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds xs E) :
    (roots xs:ℝ)+(U.map fun e => height e.p).sum ≤ height t.R := by
  rw [← M.total,(p.map _).sum_eq,List.map_append,List.sum_append]
  exact add_le_add (spent f) le_rfl

theorem fresh_valid (p : M.atoms.Perm (E++U)) (m : e∈U) : e.valid :=
  M.prime e (p.mem_iff.mpr (List.mem_append_right _ m))

theorem State.fits.paid (h : s.fits M) : 3*(roots s.xs:ℝ)≤height t.c := by
  obtain ⟨_,_,E,U,p,f,_⟩ := h
  have b : 0≤(U.map fun e => height e.p).sum := by
    apply List.sum_nonneg
    intro _ he
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp he
    exact height_nonneg (fresh_valid p m).1.pos
  linarith only [b,M.rad,rad_left p f]

end
end ABC3.Sieve
