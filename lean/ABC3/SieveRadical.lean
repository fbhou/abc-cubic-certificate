import ABC3.SieveArith
import ABC3.Primorial
import ABC3.CubicTail

namespace ABC3.Sieve
open UniqueFactorizationMonoid Finset
variable {x : ℕ} {t : Triple} {b : Window}

theorem partial_radical (n : ℕ) (hx : 0 < x) : Nat.gcd x (primorial n) ∣ radical x := by
  have sq := (squarefree_primorial n).squarefree_of_dvd (Nat.gcd_dvd_right x _)
  have hd := radical_dvd_radical (Nat.gcd_dvd_left x (primorial n)) hx.ne'
  rwa [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree sq] at hd

theorem leftover {n k : ℕ} (hx : 0 < x) (bound : x < 2^k)
    (rem : ¬ x ∣ (Nat.gcd x (primorial n))^k) :
    Nat.gcd x (primorial n) * n ≤ radical x := by
  have q : ∃ p∈x.primeFactors, n < p := by
    by_contra! h
    apply rem
    apply (Small.support_pow hx bound).trans
    apply pow_dvd_pow_of_dvd
    refine Nat.dvd_gcd radical_dvd_self ?_
    rw [Nat.radical_eq_prod_primeFactors,primorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp)),(Nat.mem_primeFactors.mp hp).1⟩
  obtain ⟨p,hp,hn⟩ := q
  have h := (Nat.mem_primeFactors.mp hp).1
  have a : (Nat.gcd x (primorial n)).Coprime p := by
    apply Nat.Coprime.symm
    rw [h.coprime_iff_not_dvd]
    exact fun g => hn.not_ge (h.dvd_primorial_iff.mp (g.trans (Nat.gcd_dvd_right _ _)))
  have d : p ∣ radical x := (Nat.mem_primeFactors.mp (by rwa [Nat.primeFactors_radical])).2.1
  exact (Nat.mul_le_mul_left _ hn.le).trans (Nat.le_of_dvd (Nat.radical_pos _)
    (a.mul_dvd_of_dvd_of_dvd (partial_radical n hx) d))

theorem lowerRad_le (e : prim = primorial 4096)
    (hx : 0<x) (h : x<2^215) : lowerRad x ≤ radical x := by
  rw [lowerRad,e]
  split
  · exact Nat.le_of_dvd (Nat.radical_pos _) (partial_radical _ hx)
  next f => exact leftover hx h (mt Nat.dvd_iff_mod_eq_zero.mp f)

def Window.includes (b : Window) (t : Triple) :=
  b.low ≤ t.c ∧ t.c ≤ b.high ∧ b.l*t.c ≤ t.a*2^160 ∧ t.a*2^160 ≤ b.h*t.c

theorem no_point (e : prim=primorial 4096) (sm : t.c<2^215) (fit : b.includes t)
    (bad : ¬t.Cubic) : ¬ point b t.a t.c := by
  obtain ⟨h,g,r,u⟩ := fit
  have a := t.ha
  have w := t.hab
  have c := t.add
  have ac := t.ac.gcd_eq_one
  rw [point,ite_eq_right (by omega),decide_eq_true_eq,show t.c-t.a=t.b by omega]
  refine fun lt => bad (lt_of_lt_of_le lt ?_)
  rw [t.splitR]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.mul_le_mul (lowerRad_le e t.ha (t.ca.trans_lt sm)) (lowerRad_le e t.hb (t.cb.trans_lt sm)))
      (lowerRad_le e t.hc sm)) _

end ABC3.Sieve
