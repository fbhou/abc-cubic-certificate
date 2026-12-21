import ABC3.Core
open UniqueFactorizationMonoid
namespace ABC3.Small

theorem support_pow {n x : ℕ} (hx : 0 < x) (h : x < 2^n) : x ∣ (radical x)^n := by
  refine (Nat.factorization_le_iff_dvd hx.ne' (pow_pos (Nat.radical_pos _) n).ne').mp ?_
  intro p
  by_cases hp : p ∈ x.primeFactors
  · have hp' : p ∈ (radical x).primeFactors := by rwa [Nat.primeFactors_radical]
    have h1 := mult_pos hp'
    have pp := (Nat.mem_primeFactors.mp hp).1
    have hd := (pp.pow_dvd_iff_le_factorization hx.ne').mpr (le_refl (x.factorization p))
    have hl : 2^(x.factorization p) ≤ 2^n := (Nat.pow_le_pow_left pp.two_le _).trans
      ((Nat.le_of_dvd hx hd).trans h.le)
    have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hn.trans (show n ≤ n * (radical x).factorization p from
      (by simpa using Nat.mul_le_mul_left n h1))
  · have hz : x.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]; simp only [Nat.mem_primeFactors] at hp; tauto
    simp [hz]

/-- Descending radicals of successive quotients. The fuel drops even if the
prime support remains unchanged. -/
def values : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, r, b =>
    if b ≤ r then [] else
    if r ≤ 1 then [1] else
      r :: (List.range (r-1)).flatMap fun i =>
        let d := i+2
        if r % d = 0 then (values n d ((b-1)/r+1)).map (r * ·) else []

theorem values_cover {x n b : ℕ} (hx : 0 < x) (small : x < 2^n) (hb : x < b) :
    x ∈ values n (radical x) b := by
  induction n generalizing x b with
  | zero => norm_num at small; omega
  | succ n ih =>
    let r := radical x
    have hr : 0 < r := Nat.radical_pos _
    have hd : r ∣ x := radical_dvd_self
    have hs : r ≤ x := Nat.le_of_dvd hx hd
    change x ∈ values (n+1) r b
    rw [values, ite_eq_right (by omega)]
    split
    next h =>
      have : x ≤ 1 := Nat.radical_le_one_iff.mp h
      simp [show x = 1 by omega]
    next h =>
      simp only [List.mem_cons]
      by_cases eq : x = r
      · exact Or.inl eq
      right
      let y := x / r
      have hy : r*y = x := Nat.mul_div_cancel' hd
      have ypos : 0 < y := Nat.div_pos hs hr
      have h2 : 2 ≤ y := by
        by_contra! h'
        rw [show y = 1 by omega, mul_one] at hy
        exact eq hy.symm
      have hlt : y < 2^n := by
        apply Nat.lt_of_mul_lt_mul_left (a:=2)
        rw [pow_succ', ← hy] at small
        exact lt_of_le_of_lt (Nat.mul_le_mul_right y (by omega : 2 ≤ r)) small
      have by' : y < (b-1)/r+1 := by
        refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hr).mpr ?_)
        rw [Nat.mul_comm, hy]; omega
      have d : radical y ∣ r := radical_dvd_radical (Nat.div_dvd_of_dvd hd) hx.ne'
      have dm : radical y ≤ r := Nat.le_of_dvd hr d
      have dp := Nat.two_le_radical_iff.mpr h2
      refine List.mem_flatMap.mpr ⟨radical y - 2, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel dp, ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp d)]
      exact List.mem_map.mpr ⟨y, ih ypos hlt by', hy⟩

theorem cap {t : Triple} {n M : ℕ} (bad : ¬t.Good) (h : t.c < 2^n)
    (limit : (2^n)^2 ≤ (M+1)^5) : t.R ≤ M := by
  have h1 := not_lt.mp bad
  have h2 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  by_contra! contra
  have := Nat.pow_le_pow_left (show M+1 ≤ t.R by omega) 5
  exact (not_le.mpr h2) (limit.trans (this.trans h1))

theorem relaxed {t : Triple} (bad : ¬t.Good) : t.R^2 ≤ t.c := by
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right t.rpos (by decide : 2*2 ≤ 5)).trans (not_lt.mp bad)
end ABC3.Small

