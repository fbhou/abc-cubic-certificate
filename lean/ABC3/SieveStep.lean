import ABC3.SieveChoice
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}

variable {T : List Key} {O : List State}

theorem branch_sound (inv : Inventory T) (ok : P.good) (h : s.fits M) {u v w : ℕ}
    (test : branch T P z s q u v w=some O) : ∃ s'∈O, s'.fits M := by
  unfold branch at test
  split at test
  next => contradiction
  next g =>
    obtain ⟨q₀,_,k⟩ := not_not.mp g
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at test
    obtain ⟨a,ta,b,tb,c,tc,rfl⟩ := test
    obtain ⟨E,U,p,f,hU⟩ := h.2.2
    let high := U.toFinset.filter (fun e => q≤e.m)
    by_cases full : high.Nonempty
    · obtain ⟨e,y,largest⟩ := Finset.exists_max_image high Atom.p full
      obtain ⟨mem,l⟩ := Finset.mem_filter.mp y
      have r := List.mem_toFinset.mp mem
      have mx : ∀ b∈U, q≤b.m → b.p≤e.p :=
        fun b i j => largest b (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr i,j⟩)
      have close := fun n O => take_sound (O:=O) (n:=n) inv ok h p f hU r l k mx
      cases kw : e.side with
      | a =>
        obtain ⟨s',m,h'⟩ := close u a (kw.symm ▸ ta)
        exact ⟨s',by simp [m],h'⟩
      | b =>
        obtain ⟨s',m,h'⟩ := close v b (kw.symm ▸ tb)
        exact ⟨s',by simp [m],h'⟩
      | c =>
        obtain ⟨s',m,h'⟩ := close w c (by rw [kw];exact tc)
        exact ⟨s',by simp [m],h'⟩
    · refine ⟨_,List.mem_cons_self,h.1,h.2.1,E,U,p,f,?_⟩
      intro b m
      have d : ¬ q≤b.m := fun y => full ⟨b,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,y⟩⟩
      exact ⟨by dsimp;omega,fun n => False.elim (n rfl)⟩

theorem execute_sound (inv : Inventory T) (ok : P.good) (h : s.fits M)
    (test : execute T P z s i=some O) : ∃ s'∈O, s'.fits M := by
  have ht := h.tight
  unfold execute at test
  dsimp only at test
  split at test
  · split at test
    next q => exact False.elim (dismiss_sound ok ht q)
    next => contradiction
  · obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp test
    exact ⟨a,List.mem_cons_self,trim_sound ok ht b⟩
  · obtain rfl := Option.some.inj test
    exact split_sound ht _ _
  · exact branch_sound inv ok ht test
  · split at test
    next q => exact False.elim (inspect_sound ok ht q)
    next => contradiction
  · obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp test
    exact ⟨a,List.mem_cons_self,clip_sound ht b⟩
  · contradiction

end
end ABC3.Sieve
