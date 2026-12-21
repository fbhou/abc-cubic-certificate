import ABC3.SieveIntervals
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


theorem down_le (v : ℤ) {l h : ℕ} {x : ℝ} (lo : l≤x) (hi : x≤h) :
    (down v l h:ℝ) ≤ v*x := by
  rw [down]
  split
  next a => rw [Int.cast_mul,Int.cast_natCast];exact mul_le_mul_of_nonneg_left lo (by exact_mod_cast a)
  next a => rw [Int.cast_mul,Int.cast_natCast];exact mul_le_mul_of_nonpos_left hi (by exact_mod_cast le_of_not_ge a)

theorem up_ge (v : ℤ) {l h : ℕ} {x : ℝ} (lo : l≤x) (hi : x≤h) :
    (v:ℝ)*x ≤ (up v l h:ℝ) := by
  rw [up]
  split
  next a => rw [Int.cast_mul,Int.cast_natCast];exact mul_le_mul_of_nonneg_left hi (by exact_mod_cast a)
  next a => rw [Int.cast_mul,Int.cast_natCast];exact mul_le_mul_of_nonpos_left lo (by exact_mod_cast le_of_not_ge a)

theorem bottom_le {f : ℕ → ℤ} {l m n : ℕ} (lo : l≤m) (hi : m≤l+n) :
    bottom f l n ≤ f m := by
  induction n with
  | zero => rw [bottom,show m=l by omega]
  | succ n h =>
    rw [bottom]
    rcases lt_or_eq_of_le hi with a|a
    · exact (min_le_left _ _).trans (h (by omega))
    · rw [a,← Nat.add_assoc];exact min_le_right _ _

theorem Ticket.floor_le (d : Ticket) (r : Row) {l m n : ℕ} (p : ℕ) (j : Side)
    (lo : l≤m) (hi : m≤n) : d.minAt r j p l n ≤ d.rate r j p m :=
  bottom_le lo (by omega)

theorem Ticket.credit (d : Ticket) (r : Row) (j : Side) {p : ℕ} (a : p≠2) (b : p≠3) (m : ℕ) :
    d.rate r j p m = d.rate r j 5 m := by
  simp [rate,Row.get,Coeff.read,a,b]

theorem Ticket.base_le (h : d.valid r) (j : Side) (p m : ℕ) (l : 0<m) (u : m≤d.r) :
    d.base p≤d.rate r j p m := by
  have m' : j∈[Side.a,.b,.c] := by cases j <;> decide
  have g (y : ℕ) (b : y∈[2,3,5]) : d.base y≤d.rate r j y m :=
    le_trans (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ m') _ b)) (d.floor_le r _ _ l u)
  by_cases a : p=2
  · subst p;exact g 2 (by decide)
  by_cases b : p=3
  · subst p;exact g 3 (by decide)
  rw [d.credit r j a b]
  simpa [Ticket.base,a,b] using g 5 (by decide)

def payment (d : Ticket) (r : Row) (e : Atom) :=
  ((d.rate r e.side e.p e.m - d.base e.p:ℤ):ℝ) * height e.p

theorem payment_nonneg (h : d.valid r) (v : e.valid) (b : e.m≤d.r) :
    0≤payment d r e :=
  mul_nonneg (Int.cast_nonneg (sub_nonneg.mpr (Ticket.base_le h _ _ _ v.2 b)))
    (height_nonneg v.1.pos)

theorem marked_le (d : Ticket) (r : Row) (f : List.Forall₂ Mark.holds xs E) :
    (((xs.map (d.extra r)).sum:ℤ):ℝ) ≤ (E.map (payment d r)).sum := by
  induction f with
  | nil => simp
  | @cons a e xs E h _ ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add]
    apply add_le_add _ ih
    rw [Ticket.extra,h.2.1,h.2.2.1]
    apply le_trans (down_le _ h.lower h.upper)
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr
      (sub_le_sub (d.floor_le r _ _ h.2.2.2.1 h.2.2.2.2) le_rfl))
      ((Nat.cast_nonneg _).trans h.lower)

end
end ABC3.Sieve
