import ABC3.Tail
namespace ABC3

structure Source where
  fees : List ℤ
  d : ℤ
  a : Column
  b : Column
  c : Column

def Source.fee (x : Source) (i : ℕ) : ℤ := x.fees[i]?.getD 0

noncomputable def Source.bill (x : Source) (t : Triple) : ℝ :=
  x.a.cost 0 t.a + x.b.cost 0 t.b + x.c.cost 0 t.c

def Source.estimate (x : Source) (i : ℕ) (t : Triple) : Prop :=
  x.bill t ≤ x.fee i + (x.d : ℝ) * bits t.c

structure Mix where
  u : ℕ
  v : ℕ
  w : ℕ
  z : ℕ

namespace Mix
def combine (k : Mix) (a b c d : ℤ) := k.u*a + k.v*b + k.w*c + k.z*d

def entries (k : Mix) (p : ℕ) :
    List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | [], _, _, _, _ => true
  | x::xs, a::as', b::bs, c::cs, d::ds =>
    decide (x - p = k.combine a b c d) && entries k p xs as' bs cs ds
  | _, _, _, _, _ => false

theorem at_index {k : Mix} {p : ℕ} (xs a b c d : List ℤ)
    (h : k.entries p xs a b c d) {i : ℕ} (hi : i < xs.length) :
    xs[i]?.getD 0 - p = k.combine (a[i]?.getD 0) (b[i]?.getD 0)
      (c[i]?.getD 0) (d[i]?.getD 0) := by
  induction xs generalizing a b c d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [entries] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa only [List.getElem?_cons_succ] using ih _ _ _ _ h.2
        (i:=i) (by simpa using hi)

def checkList (k : Mix) (p : ℕ) (x a b c d : List ℤ) : Bool :=
  decide (x.length = 120) && k.entries p x a b c d

theorem at_lookup {k : Mix} {p : ℕ} {xs a b c d : List ℤ} (h : k.checkList p xs a b c d)
    (m : ℕ) : lookup xs m - p = k.combine (lookup a m) (lookup b m) (lookup c m) (lookup d m) := by
  simp only [checkList,Bool.and_eq_true,decide_eq_true_eq] at h
  exact at_index _ _ _ _ _ h.2 (by omega : min m 120 - 1 < xs.length)

def columns (k : Mix) (p : ℕ) (x a b c d : Column) : Bool :=
  k.checkList p x.v2 a.v2 b.v2 c.v2 d.v2 &&
  k.checkList p x.v3 a.v3 b.v3 c.v3 d.v3 &&
  k.checkList p x.v5 a.v5 b.v5 c.v5 d.v5 &&
  k.checkList p x.vo a.vo b.vo c.vo d.vo

theorem factor {k : Mix} {p : ℕ} {x a b c d : Column} (h : k.columns p x a b c d)
    (q m : ℕ) : x.get q m - p =
    k.combine (a.get q m) (b.get q m) (c.get q m) (d.get q m) := by
  simp only [columns,Bool.and_eq_true] at h
  unfold Column.get
  split_ifs
  · exact at_lookup h.1.1.1 _
  · exact at_lookup h.1.1.2 _
  · exact at_lookup h.1.2 _
  · exact at_lookup h.2 _

theorem priced {k : Mix} {p : ℕ} {x a b c d : Column} (h : k.columns p x a b c d)
    (n : ℕ) : x.cost p n = k.u * a.cost 0 n + k.v * b.cost 0 n +
      k.w * c.cost 0 n + k.z * d.cost 0 n := by
  simp only [Column.cost, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro q _
  have hh := congrArg (fun v : ℤ => (v:ℝ)) (factor h q (n.factorization q))
  simp only [combine,Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_mul] at hh
  rw [hh]
  ring

def check (k : Mix) (lo hi : ℕ) (r : TailRow) (a b c d : Source) : Bool :=
  decide (r.drift = k.combine a.d b.d c.d d.d) &&
  (List.range hi).all (fun i => decide (i < lo ∨ k.combine (a.fee i) (b.fee i)
    (c.fee i) (d.fee i) ≤ r.fee)) &&
  k.columns r.w r.a a.a b.a c.a d.a &&
  k.columns r.w r.b a.b b.b c.b d.b &&
  k.columns r.w r.c a.c b.c c.c d.c

theorem apply {k : Mix} {lo hi : ℕ} {r : TailRow} {a b c d : Source}
    (proof : k.check lo hi r a b c d) {i : ℕ} (hl : lo ≤ i) (hr : i < hi)
    {t : Triple} (A : a.estimate i t) (B : b.estimate i t)
    (C : c.estimate i t) (D : d.estimate i t) : r.bound t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨⟨⟨h,fees⟩,hx⟩,hy⟩,hz⟩ := proof
  have f := List.all_eq_true.mp fees i (List.mem_range.mpr hr)
  simp only [decide_eq_true_eq,not_lt.mpr hl,false_or] at f
  have f' := (Int.cast_le (R:=ℝ)).mpr f
  unfold TailRow.bound
  rw [priced hx, priced hy, priced hz, h]
  simp only [combine,Int.cast_natCast,Int.cast_add,Int.cast_mul] at f' ⊢
  unfold Source.estimate Source.bill at A B C D
  have a' := mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (α:=ℝ) k.u)
  have b' := mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (α:=ℝ) k.v)
  have c' := mul_le_mul_of_nonneg_left C (Nat.cast_nonneg (α:=ℝ) k.w)
  have d' := mul_le_mul_of_nonneg_left D (Nat.cast_nonneg (α:=ℝ) k.z)
  linarith only [a',b',c',d',f']
end Mix
end ABC3

