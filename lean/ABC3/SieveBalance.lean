import ABC3.SieveDiscount
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


def reserveCost (d : Ticket) (L : List Atom) :=
  (L.map fun e => (d.base e.p:ℝ)*height e.p).sum

theorem balance (d : Ticket) (r : Row) (E : List Atom) (ok : ∀ e∈E, e.valid) :
    (E.map (payment d r)).sum + reserveCost d E +
      (d.a:ℝ)*height (full .a E) + d.b*height (full .b E) + d.c*height (full .c E) =
    (E.map (cost r)).sum + d.w*(E.map fun e => height e.p).sum := by
  induction E with
  | nil => simp [reserveCost,full]
  | cons e T ih =>
    have h := ok e List.mem_cons_self
    have v : ∀ e∈T, e.valid := fun _ u => ok _ (List.mem_cons_of_mem _ u)
    have hs (j : Side) : height (full j (e::T)) =
        height (part j e)+height (full j T) :=
      height_mul (part_pos _ h) (full_pos _ v)
    rw [hs,hs,hs]
    replace ih := ih v
    simp only [reserveCost,List.map_cons,List.sum_cons,payment,Ticket.rate,cost,Int.cast_sub,
      Int.cast_add,Int.cast_mul,Int.cast_natCast] at ih ⊢
    cases y : e.side <;> simp [Ticket.sl,select,part,y,height_pow] <;> linarith only [ih]

theorem unique_entry {L : List ℕ} (nd : L.Nodup) (p : ℕ) (x : ℝ) :
    (L.map (fun y => if y=p then x else 0)).sum = if p∈L then x else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨na,u⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih u]
    by_cases e : a=p
    · subst a;simp [na]
    · simp [e,Ne.symm e]

theorem height_three : height 3 ≤ 3247 := by
  have b := height_grow (pow_pos (by decide : (0:ℕ)<3) scale)
    (by decide +kernel : 3^scale≤2^3247)
  rw [height_pow,height_pow,height_two] at b
  exact le_of_mul_le_mul_left (by push_cast at b;linarith only [b])
    (show (0:ℝ)<scale by norm_num [scale])

theorem reserve_bound (M : Model t P z) (d : Ticket) (q : d.three≤0) :
    (d.two:ℝ)*scale + d.three*3247 ≤ reserveCost d M.atoms := by
  let a := (d.two:ℝ)*scale
  let b := (d.three:ℝ)*height 3
  have w : (d.three:ℝ)≤0 := by exact_mod_cast q
  have eq : reserveCost d M.atoms =
      ((M.atoms.map Atom.p).map (fun x => if x=2 then a else 0)).sum +
      ((M.atoms.map Atom.p).map (fun x => if x=3 then b else 0)).sum := by
    rw [reserveCost,← List.sum_map_add,List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    by_cases h : e.p=2
    · simp [Ticket.base,h,a]
    by_cases f : e.p=3
    · simp [Ticket.base,f,b]
    · simp [Ticket.base,h,f]
  rw [eq,unique_entry M.single,unique_entry M.single,ite_eq_left M.even]
  apply add_le_add le_rfl
  split
  · exact mul_le_mul_of_nonpos_left height_three w
  · exact mul_nonpos_of_nonpos_of_nonneg w (by norm_num)

end
end ABC3.Sieve
