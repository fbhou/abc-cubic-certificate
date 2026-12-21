import ABC3.Support
import Mathlib.Data.Nat.Sqrt
open UniqueFactorizationMonoid
namespace ABC3.Small

def inspect (n M r t z c : ℕ) : Bool :=
  if z = 0 ∨ c ≥ 2^n ∨ c^2 < (r*t*t)^5 then true else
  (List.range (M/(r*t) + 1)).all fun u =>
    decide (u < t) || decide (z % u ≠ 0) || decide (c^2 < (r*t*u)^5) || decide (u^n % z ≠ 0)

def pair (n M r t x y : ℕ) : Bool :=
  inspect n M r t (x+y) (x+y) && inspect n M r t (x-y) x && inspect n M r t (y-x) y

def cell (n M r t : ℕ) : Bool :=
  decide (t<r ∨ Nat.gcd r t ≠ 1 ∨ r.minSqFac ≠ none ∨ t.minSqFac ≠ none) ||
    (values n r (2^n)).all fun x =>
    (values n t (2^n)).all fun y => pair n M r t x y

def run (n M rMax : ℕ) : Bool :=
  (List.range (rMax+1)).all fun r =>
    decide (r=0) || (List.range (Nat.sqrt (M/r)+1)).all (cell n M r)

theorem inspect_sound {n M r t z c : ℕ} (hr : 0 < r) (ht : 0 < t) (hz : 0 < z)
    (hz' : z ≤ c) (hc : c < 2^n) (hle : t ≤ radical z) (hm : r*t*radical z ≤ M)
    (test : inspect n M r t z c) : c^2 < (r*t*radical z)^5 := by
  by_contra! bad
  have b : (r*t*t)^5 ≤ c^2 := (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _).trans bad
  have d : radical z ≤ M/(r*t) := (Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)).mpr
    (by rw [mul_comm]; exact hm)
  rw [inspect,ite_eq_right (by omega)] at test
  have test' := List.all_eq_true.mp test (radical z) (List.mem_range.mpr (by omega))
  have h1 := Nat.dvd_iff_mod_eq_zero.mp (radical_dvd_self (a:=z))
  have h2 := Nat.dvd_iff_mod_eq_zero.mp (support_pow hz (hz'.trans_lt hc))
  simp [not_lt.mpr hle,h1,h2,not_lt.mpr bad] at test'

theorem ordered {n M rMax x y z c : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : x ≤ c) (cy : y ≤ c) (cz : z ≤ c) (hc : c < 2^n)
    (hs : (x+y=z ∧ c=z) ∨ (x+z=y ∧ c=y) ∨ (y+z=x ∧ c=x))
    (cp : x.Coprime y) (hxy : radical x ≤ radical y) (hyz : radical y ≤ radical z)
    (hm : radical x * radical y * radical z ≤ M)
    (maximal : M < (rMax+1)^3) (test : run n M rMax) :
    c^2 < (radical x * radical y * radical z)^5 := by
  have hr := Nat.radical_pos x
  have ht := Nat.radical_pos y
  have hrr : radical x ≤ rMax := by
    by_contra! h
    replace h : rMax+1 ≤ radical x := h
    have hh : (rMax+1)^3 ≤ M := by
      rw [show (rMax+1)^3 = (rMax+1)*(rMax+1)*(rMax+1) by ring]
      exact (Nat.mul_le_mul (Nat.mul_le_mul h (h.trans hxy)) ((h.trans hxy).trans hyz)).trans hm
    omega
  have htt : radical y ≤ Nat.sqrt (M/radical x) := by
    rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hr, pow_two, mul_comm, ← mul_assoc]
    exact (Nat.mul_le_mul_left _ hyz).trans hm
  have co : Nat.gcd (radical x) (radical y) = 1 :=
    (Nat.Coprime.of_dvd radical_dvd_self radical_dvd_self cp).gcd_eq_one
  have p := List.all_eq_true.mp test (radical x) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,hr.ne',false_or] at p
  have q := List.all_eq_true.mp p (radical y) (List.mem_range.mpr (by omega))
  have sx := Nat.squarefree_iff_minSqFac.mp (squarefree_radical (a:=x))
  have sy := Nat.squarefree_iff_minSqFac.mp (squarefree_radical (a:=y))
  simp only [cell, sx, sy,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr hxy,co,ne_eq,not_true_eq_false,
    or_self,false_or] at q
  have k := List.all_eq_true.mp (List.all_eq_true.mp q x
    (values_cover hx (cx.trans_lt hc) (cx.trans_lt hc))) y
    (values_cover hy (cy.trans_lt hc) (cy.trans_lt hc))
  simp only [pair,Bool.and_eq_true] at k
  apply inspect_sound hr ht hz cz hc hyz hm
  rcases hs with ⟨e,f⟩ | ⟨e,f⟩ | ⟨e,f⟩
  · rw [f,← e]; exact k.1.1
  · rw [f,show z=y-x by omega]; exact k.2
  · rw [f,show z=x-y by omega]; exact k.1.2

theorem sound {n M rMax : ℕ} (limit : (2^n)^2 ≤ (M+1)^5)
    (maximal : M < (rMax+1)^3) (test : run n M rMax) (t : Triple) (hc : t.c < 2^n) :
    t.Good := by
  by_contra bad
  have h1 := cap bad hc limit
  have h2 := not_lt.mp bad
  rw [t.splitR] at h1 h2
  have useOrder : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ≤ t.c → y ≤ t.c → z ≤ t.c →
      ((x+y=z ∧ t.c=z) ∨ (x+z=y ∧ t.c=y) ∨ (y+z=x ∧ t.c=x)) → x.Coprime y →
      radical x ≤ radical y → radical y ≤ radical z →
      radical x * radical y * radical z = radical t.a * radical t.b * radical t.c → False := by
    intro x y z hx hy hz bx by' bz e co hxy hyz eq
    rw [← eq] at h1 h2
    exact not_lt_of_ge h2 (ordered hx hy hz bx by' bz hc e co hxy hyz h1 maximal test)
  have add := t.add
  rcases le_total (radical t.a) (radical t.b) with h|h
  · rcases le_total (radical t.b) (radical t.c) with g|g
    · exact useOrder _ _ _ t.ha t.hb t.hc t.ca t.cb le_rfl (by omega) t.cop h g rfl
    rcases le_total (radical t.a) (radical t.c) with k|k
    · exact useOrder _ _ _ t.ha t.hc t.hb t.ca le_rfl t.cb (by omega) t.ac k g (by ac_rfl)
    · exact useOrder _ _ _ t.hc t.ha t.hb le_rfl t.ca t.cb (by omega) t.ac.symm k h (by ac_rfl)
  · rcases le_total (radical t.a) (radical t.c) with g|g
    · exact useOrder _ _ _ t.hb t.ha t.hc t.cb t.ca le_rfl (by omega) t.cop.symm h g (by ac_rfl)
    rcases le_total (radical t.b) (radical t.c) with k|k
    · exact useOrder _ _ _ t.hb t.hc t.ha t.cb le_rfl t.ca (by omega) t.bc k g (by ac_rfl)
    · exact useOrder _ _ _ t.hc t.hb t.ha le_rfl t.cb t.ca (by omega) t.bc.symm k h (by ac_rfl)

end ABC3.Small

