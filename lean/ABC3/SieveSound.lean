import ABC3.SieveStep
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}

variable {T : List Key} {A B : List State}

def Live (M : Model t P z) (O : List State) : Prop := ∃ s∈O, s.fits M

theorem run_sound (inv : Inventory T) (ok : P.good) (live : Live M A)
    (test : run T P z n i A=some B) : Live M B := by
  induction n generalizing i A with
  | zero => rw [run] at test;obtain rfl := Option.some.inj test;exact live
  | succ n ih =>
    cases A with
    | nil => simp [Live] at live
    | cons s tail =>
      rw [run] at test
      split at test
      next => contradiction
      next a g =>
        apply ih _ test
        obtain ⟨x,m,e⟩ := live
        rcases List.mem_cons.mp m with rfl|y
        · obtain ⟨u,w,r⟩ := execute_sound inv ok e g
          exact ⟨u,List.mem_append_left _ w,r⟩
        · exact ⟨x,List.mem_append_right _ y,e⟩

theorem Trace.preserve (inv : Inventory T) (ok : P.good) (trace : Trace T P z A B)
    (live : Live M A) : Live M B := by
  induction trace with
  | replay _ _ h => exact run_sound inv ok live h
  | join _ _ ih₁ ih₂ => exact ih₂ (ih₁ live)

theorem Model.maxPower (M : Model t P z) (h : e∈M.atoms) (b : t.c≤2^n) : e.m≤n := by
  have div := part_dvd e.side h
  rw [M.product,part,ite_eq_left rfl] at div
  have g := (Nat.le_of_dvd (limb_pos _ _) div).trans ((limb_le _ _).trans b)
  have m := (Nat.pow_le_pow_left (M.prime _ h).1.two_le e.m).trans g
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp m

theorem Trace.reject (inv : Inventory T) (ok : P.good)
    (trace : Trace T P z [root i n] []) (a : 2^i≤t.c) (b : t.c≤2^n)
    (M : Model t P z) : False := by
  have l : Live M [root i n] := by
    refine ⟨_,List.mem_cons_self,?_,?_,[],M.atoms,List.Perm.refl _,.nil,?_⟩
    · have w := height_grow (pow_pos (by decide : 0<2) i) a
      rw [height_pow,height_two] at w
      simpa [root] using w
    · have w := height_grow t.hc b
      rw [height_pow,height_two] at w
      simpa [root] using w
    · exact fun e h => ⟨M.maxPower h b,fun n => False.elim (n rfl)⟩
  simpa [Live] using trace.preserve inv ok l

end
end ABC3.Sieve
