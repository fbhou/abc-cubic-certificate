import ABC3.Points
open UniqueFactorizationMonoid
namespace ABC3

structure Reserves where
  e2 : ℤ
  e3 : ℤ
  e5 : ℤ
  e7 : ℤ

def Reserves.sum (e : Reserves) := e.e2 + e.e3 + e.e5 + e.e7
noncomputable def Reserves.atPrime (e : Reserves) := reserve e.e2 e.e3 e.e5 e.e7

/-- The four columns hold charges times 10^10, without the zero-multiplicity slot. -/
structure Column where
  v2 : List ℤ
  v3 : List ℤ
  v5 : List ℤ
  vo : List ℤ

namespace Column
def get (C : Column) (p m : ℕ) : ℤ :=
  lookup (if p=2 then C.v2 else if p=3 then C.v3 else if p=5 then C.v5 else C.vo) m

def check (C : Column) (e : Reserves) (B D : ℕ) : Bool :=
  checked B D (.fixed e.e2 1024 1024) 1 C.v2 &&
  checked B D (.fixed e.e3 1623 1624) 1 C.v3 &&
  checked B D (.fixed e.e5 2377 2378) 1 C.v5 &&
  checked B D (.fixed e.e7 2874 2875) 1 C.vo &&
  checked B D .large 1 C.vo

variable {C : Column} {e : Reserves} {B D : ℕ}
theorem local_bound (hc : C.check e B D) (hd : 0 < D) {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) :
    e.atPrime p + charge B D p m ≤ (C.get p m : ℝ) * bits p := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c2,c3⟩,c5⟩,c7⟩,co⟩ := hc
  by_cases h : p ≤ 8
  · interval_cases p <;> try (exfalso; revert hp; decide)
    · simpa [Reserves.atPrime,reserve,get] using
        fixed_sound (p:=2) hd hm (by norm_num) (by norm_num) (checked_lookup c2 hm)
    · simpa [Reserves.atPrime,reserve,get] using
        fixed_sound (p:=3) hd hm (by norm_num; exact log3.1) (by norm_num; exact log3.2) (checked_lookup c3 hm)
    · simpa [Reserves.atPrime,reserve,get] using
        fixed_sound (p:=5) hd hm (by norm_num; exact log5.1) (by norm_num; exact log5.2) (checked_lookup c5 hm)
    · simpa [Reserves.atPrime,reserve,get] using
        fixed_sound (p:=7) hd hm (by norm_num; exact log7.1) (by norm_num; exact log7.2) (checked_lookup c7 hm)
  · have a : p ≠ 2 := by omega
    have b : p ≠ 3 := by omega
    have c : p ≠ 5 := by omega
    have d : p ≠ 7 := by omega
    simpa [Reserves.atPrime,reserve,get,a,b,c,d] using
      large_sound hd hm (logLarge (p:=p) (by omega)) (checked_lookup co hm)

noncomputable def cost (C : Column) (w : ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ x.primeFactors, ((C.get p (x.factorization p) : ℝ) - w) * bits p

theorem lower (hc : C.check e B D) (hd : 0 < D) (w : ℕ) {x : ℕ} (hx : 0 < x)
    (budget : B=0 ∨ (D:ℝ) ≤ 5 * (bits x - bits (radical x))) :
    (∑ p ∈ x.primeFactors, e.atPrime p) + B ≤ C.cost w x + w * bits (radical x) := by
  refine le_trans (add_le_add le_rfl (pay hx hd budget)) ?_
  rw [cost, bits_radical,Finset.mul_sum,← Finset.sum_add_distrib,paid,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hh := local_bound hc hd (Nat.mem_primeFactors.mp hp).1 (mult_pos hp)
  linarith
end Column
end ABC3

