import ABC3.Small
import Mathlib.NumberTheory.Primorial
open UniqueFactorizationMonoid
namespace ABC3.Fast

def primes : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let v := primes n
    if Nat.gcd (n+1) v = 1 then (n+1)*v else v

theorem primorial_exact (n : ℕ) : primes n = primorial n := by
  induction n with
  | zero => simp [primes]
  | succ n ih =>
    rw [primes,ih]
    by_cases one : n=0
    · subst n
      decide
    have iff : Nat.gcd (n+1) (primorial n) = 1 ↔ Nat.Prime (n+1) := by
      rw [← Nat.coprime_iff_gcd_eq_one]
      constructor
      · intro h
        obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n+1 ≠ 1)
        have a := Nat.le_of_dvd (by omega : 0 < n+1) d
        have b : ¬p ≤ n := fun e => hp.ne_one
          (Nat.eq_one_of_dvd_coprimes h d (hp.dvd_primorial_iff.mpr e))
        rwa [← show p=n+1 by omega]
      · intro h
        rw [h.coprime_iff_not_dvd,h.dvd_primorial_iff];omega
    conv_rhs => rw [primorial, Finset.range_add_one,Finset.filter_insert]
    by_cases hp : Nat.Prime (n+1)
    · rw [ite_eq_left hp, ite_eq_left (iff.mpr hp), Finset.prod_insert (by simp)]
      rfl
    · rw [ite_eq_right hp, ite_eq_right (mt iff.mp hp)]
      rfl

theorem gcd_eq_radical {n m : ℕ} (hn : n ≠ 0) (h : radical n ≤ m) :
    Nat.gcd n (primes m) = radical n := by
  rw [primorial_exact]
  apply Nat.dvd_antisymm
  · have sq := (squarefree_primorial m).squarefree_of_dvd (Nat.gcd_dvd_right n _)
    have hd := radical_dvd_radical (Nat.gcd_dvd_left n (primorial m)) hn
    rwa [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree sq] at hd
  · exact Nat.dvd_gcd radical_dvd_self (dvd_trans squarefree_radical.dvd_primorial
      (primorial_dvd_primorial h))

def inspect (n M r t z c : ℕ) : Bool :=
  if z = 0 ∨ c ≥ 2^n ∨ c^2 < (r*t*t)^5 then true else
    let g := Nat.gcd z (primes (M/(r*t)))
    decide (c^2 < (r*t*g)^5) || decide (g^n % z ≠ 0)

theorem inspect_implies {n M r t z c : ℕ} (zc : z ≤ c) (test : inspect n M r t z c) :
    Small.inspect n M r t z c := by
  unfold inspect at test
  unfold Small.inspect
  split
  · rfl
  next fail =>
    rw [ite_eq_right fail] at test
    apply List.all_eq_true.mpr
    intro u hu
    have um : u ≤ M/(r*t) := Nat.le_of_lt_succ (List.mem_range.mp hu)
    by_cases nz : u=0
    · subst u
      have h : z ≠ 0 := by tauto
      simp [h]
    have hz : z ≠ 0 := by tauto
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_contra! bad
    rcases bad with ⟨⟨⟨_,_⟩,bd⟩,dv⟩
    have dd := radical_dvd_radical (Nat.dvd_iff_mod_eq_zero.mpr dv) (pow_ne_zero n nz)
    have hr : radical z ∣ u := by
      by_cases zero : n=0
      · rw [zero,pow_zero,radical_one] at dd
        exact dvd_trans dd (one_dvd _)
      rw [radical_pow _ zero] at dd
      exact dvd_trans dd radical_dvd_self
    have ge := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) hr
    have eq := gcd_eq_radical hz (ge.trans um)
    have gt := (Nat.pow_le_pow_left (Nat.mul_le_mul_left (r*t) ge) 5).trans bd
    have dv' := Small.support_pow (Nat.pos_of_ne_zero hz) (n:=n) (by omega)
    simp [eq,not_lt.mpr gt,Nat.dvd_iff_mod_eq_zero.mp dv'] at test

def pair (n M r t x y : ℕ) : Bool :=
  inspect n M r t (x+y) (x+y) && inspect n M r t (x-y) x && inspect n M r t (y-x) y

def cell (n M r t : ℕ) : Bool :=
  decide (t<r ∨ Nat.gcd r t ≠ 1 ∨ r.minSqFac ≠ none ∨ t.minSqFac ≠ none) ||
    (Small.values n r (2^n)).all fun x =>
    (Small.values n t (2^n)).all fun y => pair n M r t x y

theorem cell_sound {n M r t : ℕ} (h : cell n M r t) : Small.cell n M r t := by
  simp only [cell, Small.cell,Bool.or_eq_true,List.all_eq_true,pair,Small.pair,Bool.and_eq_true] at *
  apply Or.imp_right _ h
  intro good x hx y hy
  obtain ⟨⟨a,b⟩,c⟩ := good x hx y hy
  exact ⟨⟨inspect_implies le_rfl a,inspect_implies (Nat.sub_le _ _) b⟩,
    inspect_implies (Nat.sub_le _ _) c⟩

end ABC3.Fast

