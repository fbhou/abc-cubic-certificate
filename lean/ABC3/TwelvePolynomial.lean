import ABC3.TwelveDocket
import ABC3.TwelveResidual

namespace ABC3.Twelve.FiniteCost

def matched (j i : ℕ) :=
  let v := (translated j i).info
  decide (v.j=j ∧ v.i=i ∧ v.input=Table.row j i)

variable {p j i : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem agreement (h : Table.listed j i) :
    (translated j i).info.i=i ∧ (translated j i).info.input=Table.row j i := by
  have t := Table.check_at (f:=matched) h (by decide +kernel) (by decide +kernel)
  exact (of_decide_eq_true t).2

def special (p : ℕ) := p=2 ∨ p=3

theorem spec_p (hp : special p) :
    (factors p).p=p ∧ (factors p).checked := by
  rcases hp with rfl|rfl
  · exact ⟨rfl,checked2⟩
  · exact ⟨rfl,checked3⟩

def table (j i : ℕ) := (translated j i).info.translated

theorem expansion_verified (h : Table.listed j i) (hp : special p) (di : Bool) :
    transTest (Table.row j i) (table j i) ∧
    primaryTest p i (Table.row j i) (table j i) ∧
    verticalTest p di i (table j i) ((factors p).get i di) := by
  have g := (translated j i).valid
  obtain ⟨r,s⟩ := agreement h
  simp only [mask,Bool.and_eq_true] at g
  have a : (translated j i).info.test (factors p) := by
    rcases hp with rfl|rfl
    · exact g.1.2
    · exact g.2
  have v := g.1.1
  simp only [Shift.test,(spec_p hp).1,Bool.and_eq_true,r,s] at a
  rw [s] at v
  cases di
  · exact ⟨v,a.1.1,a.1.2⟩
  · exact ⟨v,a.1.1,a.2⟩

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open Polynomial

variable {p j i k : ℕ}
theorem poly_eval {R : Type} [CommRing R] (x : ℕ) (f : List ℕ) :
    Packet.eval (x:R) f = (poly x f:R) := by
  induction f with
  | nil => simp [Packet.eval,poly]
  | cons a f ih => rw [Packet.eval,poly,ih,Nat.cast_add,Nat.cast_mul]

theorem poly_degree {x : ℤ[X]} (h : x.natDegree ≤ 1) (f : List ℕ) :
    (Packet.eval x f).natDegree ≤ f.length := by
  induction f with
  | nil => simp [Packet.eval]
  | cons a f ih =>
    rw [Packet.eval,List.length_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by omega)

theorem test_eq {f g : List ℕ} (h : transTest f g) :
    Packet.eval (X+1 : ℤ[X]) f = Packet.eval X g := by
  simp only [transTest,Bool.and_eq_true,decide_eq_true_eq] at h
  refine eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun i : Fin (f.length+1) => (i.val:ℤ)) ?_ ?_ ?_
  · exact fun _ _ ab => Fin.ext (Nat.cast_injective ab)
  · intro u
    let m := evalRingHom (u.val:ℤ)
    have eq : poly (1+u.val) f=poly u.val g := of_decide_eq_true
      (List.all_eq_true.mp h.2 _ (List.mem_range.mpr u.isLt))
    change m _=m _
    have e : m X=(u.val:ℤ) := by simp [m]
    rw [Packet.eval_map,Packet.eval_map,map_add,e,map_one,
        show (u.val:ℤ)+1=↑(1+u.val:ℕ) by push_cast;ring,
        poly_eval,poly_eval,eq]
  · have a := poly_degree
      (show (X+1 : ℤ[X]).natDegree≤1 from (natDegree_add_le _ _).trans (by simp)) f
    have b := poly_degree (show (X:ℤ[X]).natDegree≤1 by simp) g
    rw [Fintype.card_fin];omega

theorem eval_at {R : Type} [CommRing R] (x : R) (h : Table.listed j i) :
    Packet.eval x (Table.row j i)=Packet.eval (x-1) (table j i) := by
  have eq := test_eq (expansion_verified h (p:=2) (.inl rfl) false).1
  let m : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) (x-1)
  have v := congrArg m eq
  rw [Packet.eval_map,Packet.eval_map,map_add,map_one,show m X=x-1 by simp [m],
      sub_add_cancel] at v
  exact v

theorem fact_eq (k : ℕ) : factorial k=k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [factorial,Nat.factorial_succ,ih]

theorem fact_value (hp : special p) (prime : p.Prime) (hk : k<42) :
    ((factors p).valuation[k]?.getD 0)=k.factorial.factorization p := by
  have g := (Bool.and_eq_true_iff.mp (spec_p hp).2).1
  have e := of_decide_eq_true (List.all_eq_true.mp g k (List.mem_range.mpr hk))
  have n := (Nat.factorial_pos k).ne'
  rw [fact_eq,(spec_p hp).1,← Nat.dvd_iff_mod_eq_zero,Ne,← Nat.dvd_iff_mod_eq_zero,
      prime.pow_dvd_iff_le_factorization n,prime.pow_dvd_iff_le_factorization n] at e
  omega

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.Packet
open Polynomial Interpolation
noncomputable section
variable {E : Type} [Field E] {p j i : ℕ} {V : PrimeVal E p}
  {x : E} {t s b : ℚ}

def strongerCoef (p i k : ℕ) := i*(if p=2 then 2 else 1)+i.factorial.factorization p-k.factorial.factorization p

theorem stronger_measure (h : Table.listed j i) (v : V.At t (x-1)) (hp : p ∣ 12)
    (bound : ∀ k : ℕ, 2*i+1≤k → (2*i+1:ℕ)*t+b ≤ strongerCoef p i k + k*t) :
    V.At ((2*i+1:ℕ)*t+b) (lead j (Table.row j i) x - trail (Table.row j i) x) := by
  rw [← at_point]
  apply PrimeVal.power_at v
  intro k hk
  have h0 := Table.range h
  have hu : j.Coprime 12 := by
    have j0 := h.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at j0
    rcases j0 with rfl|rfl <;> decide
  have ne : ¬p ∣ j := fun d => V.prime.ne_one ((hu.coprime_dvd_left d).eq_one_of_dvd hp)
  have e := normalized_content h0.1 h0.2 V.prime hp ne (factor_dvd (Nat.zero_le i))
    (contact h) hk
  have m : (if p=2 then 2 else 1) ≤ Nat.factorization 12 p := by
    split
    next e =>
      subst p
      exact (V.prime.pow_dvd_iff_le_factorization (by decide : (12:ℕ)≠0)).mp (by decide)
    next => exact V.prime.factorization_pos_of_dvd (by decide) hp
  have g : strongerCoef p i k ≤ ((taylor 1 (error j i)).coeff k).natAbs.factorization p :=
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left i m) _) _).trans e
  refine ⟨strongerCoef p i k,?_,bound k (nonzero_index h hk)⟩
  exact (show V.At _ _ from (V.int_order hk).ge).weaken (by exact_mod_cast g)

end
end ABC3.Twelve.Packet

