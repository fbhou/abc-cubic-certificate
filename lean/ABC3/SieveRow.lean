import ABC3.SieveInventory
import ABC3.TwelveHigh

namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}

/-- Nonnegative integer combinations used by the tree. -/
def mix : ℕ → List Twelve.Test
  | 0 => []
  | 1 => [.B]
  | 2 => [.C]
  | 3 => [.X]
  | 4 => [.B,.C]
  | 5 => [.B,.C,.X,.X]
  | 6 => [.D]
  | _ => [.S]

def col (u : Twelve.Test) (j : Side) (p m : ℕ) : ℤ := (chooseCol u.src j).get p m
def sumCol (ts : List Twelve.Test) (j : Side) (p m : ℕ) :=
  (ts.map (fun u => col u j p m)).sum
def drift (ts : List Twelve.Test) := (ts.map (fun u => u.src.d)).sum
def quoteAt (ts : List Twelve.Test) (i : ℕ) :=
  (ts.map (fun u => u.src.fee i+295)).sum

def rowOK (k : ℕ) :=
  decide ((byId k).d=drift (mix k)) &&
  [Side.a,.b,.c].all (fun j => [2,3,5,7].all (fun p =>
    (List.range 120).all fun m => decide
      ((byId k).get j p (m+1)=sumCol (mix k) j p (m+1))))

def represent (p : ℕ) := if p=2 then 2 else if p=3 then 3 else if p=5 then 5 else 7

theorem col_fixed (u : Twelve.Test) (j : Side) (p m : ℕ) :
    col u j (represent p) (min m 120)=col u j p m := by
  unfold represent
  split_ifs <;> simp_all [col,Column.get,lookup]

theorem value_fixed (r : Row) (j : Side) (p m : ℕ) :
    r.get j (represent p) (min m 120)=r.get j p m := by
  unfold represent
  split_ifs <;> simp_all [Row.get,Coeff.read]

theorem decoded (ok : rowOK n) (e : Atom) (v : e.valid) :
    (byId n).get e.side e.p e.m =
      sumCol (mix n) e.side e.p e.m := by
  have a : e.side∈[Side.a,.b,.c] := by cases e.side <;> decide
  have b : represent e.p ∈ [2,3,5,7] := by unfold represent;split_ifs <;> decide
  have w := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ a) _ b)
      (min e.m 120-1) (List.mem_range.mpr (by omega))
  have u := v.2
  rw [decide_eq_true_eq,Nat.sub_add_cancel (by omega),value_fixed] at w
  refine w.trans ?_
  unfold sumCol
  exact congrArg List.sum (List.map_congr_left (fun u _ => col_fixed _ _ _ _))

def charged (ts : List Twelve.Test) (e : Atom) :=
  (sumCol ts e.side e.p e.m:ℝ)*height e.p

variable {k l h : ℕ}
theorem one_row {τ : Twelve.Test} (f : Twelve.Five t) (a : τ.uses t i) :
    ((factors t).map (fun e => (contribution τ.src e:ℝ)*height e.p)).sum ≤
      ((τ.src.fee i+295:ℤ):ℝ)*scale + τ.src.d*height t.c := by
  have b := f τ i a
  rw [Source.estimate,Twelve.extra_fee τ (τ.applicable a)] at b
  change τ.src.bill t≤((τ.src.fee i+295:ℤ):ℝ) + τ.src.d * bits t.c at b
  rw [source_total,height]
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) scale)]

theorem compound (f : Twelve.Five t) (ts : List Twelve.Test)
    (a : ∀ τ∈ts, τ.uses t i) :
    ((factors t).map (charged ts)).sum ≤
      (quoteAt ts i:ℝ)*scale + drift ts*height t.c := by
  induction ts with
  | nil =>
    have z : charged [] = fun _ => 0 := by funext e;simp [charged,sumCol]
    simp [z,quoteAt,drift]
  | cons τ ts ih =>
    have h := ih (fun u v => a u (List.mem_cons_of_mem _ v))
    have eq : charged (τ::ts)=fun e => (contribution τ.src e:ℝ)*height e.p+charged ts e := by
      funext e
      simp only [charged,sumCol,List.map_cons,List.sum_cons,Int.cast_add,add_mul]
      rfl
    rw [eq,List.sum_map_add]
    simp only [quoteAt,drift,List.map_cons,List.sum_cons,Int.cast_add] at h ⊢
    have w := one_row f (a τ List.mem_cons_self)
    simp only [Int.cast_add] at w
    linarith only [h,w]

def usable (i k : ℕ) (z : Sector) :=
  decide (quoteAt (mix k) i ≤ z.fee k) &&
    (mix k).all (fun τ => decide (τ.start ≤ i ∧ i<τ.stop))

theorem brings (f : Twelve.Five t) (cell' : cell t i) (ok : rowOK k)
    (q : usable i k z) :
    ((factors t).map (cost (byId k))).sum ≤
      (z.fee k:ℝ)*scale + (byId k).d*height t.c := by
  have d := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨c,u⟩ := Bool.and_eq_true_iff.mp q
  have h : ∀ τ∈mix k, τ.uses t i := by
    intro τ m
    obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp u _ m)
    exact ⟨a,b,cell'⟩
  have b := compound f _ h
  have m : (factors t).map (cost (byId k))=(factors t).map (charged (mix k)) := by
    apply List.map_congr_left
    intro e v
    rw [cost,decoded ok _ (valid_atom v)];rfl
  rw [m,d]
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (of_decide_eq_true c)) (by positivity)) le_rfl)

end
end ABC3.Sieve
