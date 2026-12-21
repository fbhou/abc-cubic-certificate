import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Polynomial Finset

namespace ABC3.Interpolation
noncomputable section

def mark (s : Finset ℕ) (w : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ s, monomial i (w i)

def weights (s : Finset ℕ) (w : ℕ → ℤ) (K : ℤ) : Prop :=
  ∀ i ∈ s, w i * (∏ j ∈ s.erase i, ((i:ℤ)-j)) = K

theorem sum_formula {s : Finset ℕ} {w : ℕ → ℤ} {K : ℤ}
    (h : weights s w K) (P : ℤ[X]) (d : P.degree < s.card) :
    (∑ i ∈ s, w i * P.eval (i:ℤ)) = K * P.coeff (s.card-1) := by
  let c : ℤ →+* ℚ := Int.castRingHom ℚ
  let v : ℕ → ℚ := fun i => (i:ℚ)
  have inj : Set.InjOn v s := by
    intro i _ j _ hij
    exact Nat.cast_injective (R:=ℚ) hij
  have hP := Lagrange.coeff_eq_sum inj
    ((degree_map_le (f:=c) (p:=P)).trans_lt d)
  rw [coeff_map] at hP
  apply Int.cast_injective (α:=ℚ)
  change c _ = c _
  rw [map_mul,hP,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : v i = c i := by simp [v,c]
  have prod : ∏ j ∈ s.erase i, (v i - v j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr (fun e => ne (inj hi mem e).symm)
  have hw : c (w i) * (∏ j ∈ s.erase i, (v i - v j)) = c K := by
    simpa [v] using congrArg c (h i hi)
  rw [map_mul,← hw]
  have ev : (P.map c).eval (v i) = c (P.eval (i:ℤ)) := by rw [hv,eval_map_apply]
  rw [ev]
  field_simp

set_option maxHeartbeats 1500000 in
theorem moment {s : Finset ℕ} {w : ℕ → ℤ} {K : ℤ} (h : weights s w K)
    (P : ℤ[X]) : K ∣ ∑ i ∈ s, w i * P.eval (i:ℤ) := by
  let Q := Lagrange.nodal s (fun i => (i:ℤ))
  let R := P %ₘ Q
  have hR : R.degree < s.card := by
    have d : Q.degree = s.card := Lagrange.degree_nodal
    rw [← d]
    exact degree_modByMonic_lt P Lagrange.nodal_monic
  refine ⟨R.coeff (s.card-1), ?_⟩
  refine Eq.trans ?_ (sum_formula h R hR)
  apply Finset.sum_congr rfl
  intro i hi
  have e : Q.eval (i:ℤ)=0 := Lagrange.eval_nodal_at_node (s:=s) (v:=fun j : ℕ => (j:ℤ)) hi
  have h' := congrArg (Polynomial.eval (i:ℤ)) (modByMonic_add_div P Q)
  simp only [eval_add,eval_mul,e,zero_mul,add_zero] at h'
  exact congrArg (w i * ·) h'.symm

theorem taylor_moment (s : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) :
    (k.factorial:ℤ) * (taylor 1 (mark s w)).coeff k =
    ∑ i ∈ s, w i * (descPochhammer ℤ k).eval (i:ℤ) := by
  rw [taylor_coeff,mark,map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hasseDeriv_monomial,eval_monomial,one_pow,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem divisibility {s : Finset ℕ} {w : ℕ → ℤ} {K : ℤ} (h : weights s w K)
    (k : ℕ) : K ∣ (k.factorial:ℤ) * (taylor 1 (mark s w)).coeff k := by
  rw [taylor_moment]
  exact moment h (descPochhammer ℤ k)

theorem exact_contact {s : Finset ℕ} {w : ℕ → ℤ} {K : ℤ} (h : weights s w K)
    {n : ℕ} (card : s.card = n+1) :
    (∀ k < n, (taylor 1 (mark s w)).coeff k = 0) ∧
    (n.factorial:ℤ) * (taylor 1 (mark s w)).coeff n = K := by
  have aux (k : ℕ) (hk : k ≤ n) :
      (k.factorial:ℤ) * (taylor 1 (mark s w)).coeff k =
        K * (descPochhammer ℤ k).coeff n := by
    have deg : (descPochhammer ℤ k).degree < s.card := by
      rw [degree_eq_natDegree (monic_descPochhammer ℤ k).ne_zero,descPochhammer_natDegree,card]
      exact_mod_cast Nat.lt_succ_of_le hk
    rw [taylor_moment,sum_formula h _ deg,card,Nat.add_sub_cancel]
  constructor
  · intro k hk
    have hk' : (descPochhammer ℤ k).natDegree < n := by rwa [descPochhammer_natDegree]
    have eq := aux k hk.le
    rw [coeff_eq_zero_of_natDegree_lt hk',mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (Nat.factorial_pos k).ne')
  · have H := (monic_descPochhammer ℤ n).coeff_natDegree
    rw [descPochhammer_natDegree] at H
    rw [aux n le_rfl,H,mul_one]

end
end ABC3.Interpolation

