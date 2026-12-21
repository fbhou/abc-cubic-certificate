import ABC3.Logarithms

/-! Signed, directed arithmetic at 10^-16 precision. -/
namespace ABC3.Directed
open Real
open ABC3.Logarithms

abbrev S : ℕ := scale
theorem positive : (0:ℝ) < S := by norm_num [S,scale]

structure I where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

def I.has (q : I) (x : ℝ) : Prop := (q.lo:ℝ) ≤ S*x ∧ (S:ℝ)*x ≤ q.hi

def zero : I := ⟨0,0⟩
def point (v : ℤ) : I := ⟨v*S,v*S⟩
def add (u v : I) : I := ⟨u.lo+v.lo,u.hi+v.hi⟩
def neg (u : I) : I := ⟨-u.hi,-u.lo⟩
def sub (u v : I) := add u (neg v)
def times (u : I) (n : ℕ) : I := ⟨n*u.lo,n*u.hi⟩
def divide (u : I) (n : ℕ) : I := ⟨u.lo/n,-((-u.hi)/n)⟩
def mulRat (u : I) (n d : ℕ) := divide (times u n) d
def rat (n d : ℕ) := divide (point n) d
def segment (a b : ℕ) : I := ⟨raw a b, (raw a b:ℤ)+100⟩

variable {u v : I} {x y : ℝ}

theorem has_zero : zero.has 0 := by simp [zero,I.has]
theorem has_point (v : ℤ) : (point v).has v := by simp [point,I.has,mul_comm]
theorem I.has.add (a : u.has x) (b : v.has y) : (Directed.add u v).has (x+y) := by
  change (((u.lo+v.lo:ℤ):ℝ) ≤ (S:ℝ)*(x+y) ∧ (S:ℝ)*(x+y) ≤ ((u.hi+v.hi:ℤ):ℝ))
  rw [Int.cast_add,Int.cast_add,mul_add]
  exact ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩
theorem I.has.neg (a : u.has x) : (Directed.neg u).has (-x) := by
  simpa only [I.has,Directed.neg,Int.cast_neg,mul_neg,neg_le_neg_iff,and_comm] using
    (show (u.lo:ℝ) ≤ S*x ∧ (S:ℝ)*x ≤ u.hi from a)
theorem I.has.sub (a : u.has x) (b : v.has y) : (Directed.sub u v).has (x-y) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem I.has.times (a : u.has x) (n : ℕ) : (Directed.times u n).has (n*x) := by
  unfold I.has Directed.times
  simp only [Int.cast_mul,Int.cast_natCast,mul_left_comm (S:ℝ) (n:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left a.1 (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg _)⟩

theorem floor_le (a : ℤ) {n : ℕ} (hn : 0 < n) : ((a/n:ℤ):ℝ)*n ≤ a := by
  exact_mod_cast Int.ediv_mul_le a (show (n:ℤ) ≠ 0 by omega)

theorem I.has.divide (a : u.has x) {n : ℕ} (hn : 0 < n) : (Directed.divide u n).has (x/n) := by
  unfold I.has Directed.divide
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  refine ⟨(floor_le _ hn).trans a.1,a.2.trans ?_⟩
  have h := floor_le (-u.hi) hn
  rw [Int.cast_neg] at h ⊢
  linarith

theorem I.has.mulRat (a : u.has x) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (Directed.mulRat u n d).has (n*x/d) := (a.times n).divide hd
theorem has_rat (n : ℕ) {d : ℕ} (hd : 0 < d) : (rat n d).has ((n:ℝ)/d) := by
  simpa only [rat,Int.cast_natCast] using (has_point n).divide hd

def total {α : Type} (l : List α) (f : α → I) : I :=
  ⟨(l.map fun i => (f i).lo).sum,(l.map fun i => (f i).hi).sum⟩
theorem has_total {α : Type} (l : List α) {f : α → I} {g : α → ℝ}
    (h : ∀ i ∈ l, (f i).has (g i)) : (total l f).has (l.map g).sum := by
  induction l with
  | nil => exact has_zero
  | cons a l ih =>
    have H := (h a List.mem_cons_self).add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
    simpa only [total, Directed.add, List.map_cons, List.sum_cons] using H

theorem has_segment {x y : ℕ} (hy : 0 < y) (hl : y ≤ x) (hu : x ≤ 2*y) :
    (segment (x-y) (x+y)).has (log ((x:ℝ)/y)) := by
  have h := raw_error (x-y) (x+y) (by omega) (by omega)
  have eq : (1+((x-y:ℕ):ℝ)/((x+y:ℕ):ℝ))/(1-((x-y:ℕ):ℝ)/((x+y:ℕ):ℝ))=(x:ℝ)/y := by
    rw [Nat.cast_sub hl,Nat.cast_add]
    have hx : 0 < x := by omega
    have aux : 0 < (1:ℝ) - ((x:ℝ)-y)/(x+y) := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith [show (0:ℝ) < y by positivity]
    rw [div_eq_div_iff aux.ne' (by positivity)]
    field_simp
    ring
  dsimp only at h
  rw [eq] at h
  simpa only [segment,I.has,Int.cast_natCast,Int.cast_add,Int.cast_ofNat] using h

def two := segment 1 3
theorem has_two : two.has (log 2) := by
  simpa [two] using has_segment (show 0 < 1 by decide) (by decide : 1 ≤ 2) (by decide)

def logUp (a b : ℕ) :=
  let k := (a/b).log2
  let d := 2^k*b
  add (times two k) (segment (a-d) (a+d))
def logQ (a b : ℕ) := if a < b then neg (logUp b a) else logUp a b

theorem has_logUp {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    (logUp a b).has (log ((a:ℝ)/b)) := by
  have ha : 0 < a := hb.trans_le h
  let k := (a/b).log2
  have pos := Nat.div_pos h hb
  have lower := (Nat.le_div_iff_mul_le hb).mp (Nat.log2_self_le pos.ne')
  have upper : a ≤ 2*(2^k*b) := by
    have H : a/b < 2^(k+1) := (Nat.log_lt_iff_lt_pow (by decide) pos.ne').mp
      (by unfold k; rw [Nat.log2_eq_log_two];omega)
    rw [Nat.div_lt_iff_lt_mul hb,pow_succ',mul_assoc] at H
    exact H.le
  have hs := has_segment (show 0 < 2^k*b by positivity) lower upper
  have hh := (has_two.times k).add hs
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at hh
  rw [log_div (by positivity) (by positivity)]
  rw [show (k:ℝ) * log 2 + (log a - (k * log 2 + log b)) = log a - log b by ring] at hh
  exact hh

theorem has_logQ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (logQ a b).has (log ((a:ℝ)/b)) := by
  unfold logQ
  split
  next h =>
    have e := (has_logUp ha h.le).neg
    rw [log_div (by positivity) (by positivity),neg_sub] at e
    rw [log_div (by positivity) (by positivity)]
    exact e
  next h => exact has_logUp hb (not_lt.mp h)

end ABC3.Directed

