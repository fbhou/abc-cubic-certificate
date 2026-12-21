import ABC3.SieveFrontier
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


def Inventory (T : List Key) :=
  (∀ a∈T, a.accurate) ∧
  ∀ i g, T[i]?=some g → ∀ p : ℕ, p.Prime → p<g.p → ∃ a∈T.take i, a.p=p

theorem names_eq (f : List.Forall₂ Mark.holds xs E) :
    xs.map (fun m => m.key.p)=E.map Atom.p := by
  induction f with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,ih,a.2.1]

theorem candidate_fits (h : s.fits M) (p : M.atoms.Perm (E++U))
    (f : List.Forall₂ Mark.holds s.xs E)
    (w : ∀ e∈U, s.unmarked e) (mem : e∈U) (l : q≤e.m) (k : s.stage≤q)
    (largest : ∀ a∈U, q≤a.m → a.p≤e.p)
    (ag : g.accurate) (eq : g.p=e.p) :
    ready s z q e.side g ∧ (candidate s z q e.side g).fits M := by
  have perm : M.atoms.Perm ((e::E)++U.erase e) :=
    p.trans (((List.perm_cons_erase mem).append_left E).trans List.perm_middle)
  have ne : e.p∉E.map Atom.p ∧ e.p∉(U.erase e).map Atom.p := by
    have nd := (perm.map Atom.p).nodup M.single
    rw [List.map_append,List.map_cons,List.cons_append] at nd
    simpa using nd.notMem
  have m : ¬ (s.xs.any fun a => a.key.p == g.p) := by
    simp only [List.any_eq_true,beq_iff_eq]
    rintro ⟨a,ha,ae⟩
    apply ne.1
    rw [← names_eq f]
    exact List.mem_map.mpr ⟨a,ha,ae.trans eq⟩
  have le := ag.2.2.1
  rw [eq] at le
  obtain ⟨g₁,g₂⟩ := remaining h p f mem (le_refl e.m)
  have cc : mass s.xs e.side+z.minimum e.side + e.m*g.lo ≤ s.h := by
    have y : (e.m:ℝ)*g.lo≤e.m*height e.p := mul_le_mul_of_nonneg_left le (by positivity)
    exact_mod_cast (show (mass s.xs e.side:ℝ)+z.minimum e.side+(e.m:ℝ)*g.lo≤s.h by
      linarith only [g₂,h.2.1,y])
  have limit : s.limit=0 ∨ g.p<s.limit :=
    or_iff_not_imp_left.mpr (fun n => eq ▸ (w _ mem).2 n (k.trans l))
  constructor
  · rw [ready,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨limit,?_,?_⟩,by rw [Bool.eq_false_iff.mpr m];rfl⟩
    · exact_mod_cast (show 3*((roots s.xs:ℝ)+g.lo)≤s.h by linarith only [g₁,le])
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _).trans cc
  · refine ⟨h.1,h.2.1,e::E,U.erase e,perm,.cons ⟨ag,eq,rfl,l,le_min (w _ mem).1 ?_⟩ f,?_⟩
    · apply (Nat.le_div_iff_mul_le ag.2.1).mpr
      omega
    intro b hb
    have u := List.mem_of_mem_erase hb
    refine ⟨(w _ u).1,?_⟩
    intro _ bq
    change b.p<g.p
    rw [eq]
    exact lt_of_le_of_ne (largest b u bq) (fun v => ne.2 (List.mem_map.mpr ⟨b,hb,v⟩))

variable {T : List Key} {O : List State}

theorem take_sound (inv : Inventory T) (ok : P.good) (h : s.fits M)
    (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds s.xs E)
    (w : ∀ e∈U, s.unmarked e) (mem : e∈U) (l : q≤e.m) (k : s.stage≤q)
    (largest : ∀ a∈U, q≤a.m → a.p≤e.p)
    (test : takeSide T P z s q e.side n=some O) : ∃ s'∈O, s'.fits M := by
  simp only [takeSide] at test
  split at test
  next c =>
    obtain rfl := Option.some.inj test
    cases u : T[n%128]? with
    | none =>
      rw [u,Option.getD_none] at c
      simp [cutoff] at c
    | some g =>
      rw [u,Option.getD_some] at c
      have v := inv.1 _ (List.mem_of_getElem? u)
      have m := cutoff_sound ok h v p f w mem l k c
      obtain ⟨a,ha,d⟩ := inv.2 _ _ u _ (fresh_valid p mem).1 m
      have a' := inv.1 _ (List.mem_of_mem_take ha)
      obtain ⟨r,o⟩ := candidate_fits h p f w mem l k largest a' d
      exact ⟨_,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,r⟩,rfl⟩,o⟩
  next => contradiction

end
end ABC3.Sieve
