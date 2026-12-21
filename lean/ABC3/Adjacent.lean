import ABC3.Content

/-! Polynomial identity for adjacent Padé orders. -/
namespace ABC3.Interpolation
open Polynomial Finset
noncomputable section
variable {N j i : ℕ}

def forward (N j i : ℕ) : ℤ[X] :=
  ∑ k ∈ range (i+1), C (rawA N j i k)*X^k

def backward (N j i : ℕ) : ℤ[X] :=
  ∑ k ∈ range (i+1), C (rawA N j i (i-k))*X^k

def residual (N j i : ℕ) : ℤ[X] :=
  X^j * (forward N j i).comp (X^N) - (backward N j i).comp (X^N)

theorem split_mark (hj : 0<j) (hn : j<N) (i : ℕ) :
    mark (nodes N j i) (signed N j i) = residual N j i := by
  have hN := hj.trans hn
  have inj : Function.Injective (fun k => N*k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hN h
  have inj' : Function.Injective (fun k => N*k+j) := fun _ _ h => inj (Nat.add_right_cancel h)
  have modm (k : ℕ) : (N*k+j)%N = j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hn]
  have divm (k : ℕ) : (N*k+j)/N = k := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hn,zero_add]
  have dis : Disjoint ((range (i+1)).image (fun k => N*k))
      ((range (i+1)).image (fun k => N*k+j)) := by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,e⟩ := mem_image.mp h2
    have h := modm b
    rw [e,Nat.mul_mod_right] at h
    omega
  rw [mark,nodes,sum_union dis,sum_image inj.injOn,sum_image inj'.injOn]
  simp only [residual,forward,backward,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    ← C_mul_X_pow_eq_monomial,signed,Nat.mul_mod_right,divm,modm,Nat.mul_div_cancel_left _ hN,
    ite_true,ite_eq_right hj.ne',map_neg,Finset.sum_neg_distrib,← pow_mul,Finset.mul_sum]
  rw [sub_eq_neg_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_add];ring

theorem residual_dvd (hj : 0<j) (hn : j<N) (i : ℕ) :
    (X-1)^(2*i+1) ∣ residual N j i := by
  rw [← split_mark hj hn]
  have e := (pade_contact hj hn i).1
  have eq := X_pow_dvd_iff.mpr e
  rw [taylor_apply,← X_sub_C_pow_dvd_iff,map_one] at eq
  exact eq

theorem transfer_pow {P L : ℤ[X]} {n : ℕ} (hn : 0<N) (hl : L.eval 1 ≠ 0)
    (h : (X-1)^n ∣ L * P.comp (X^N)) : (X-1)^n ∣ P := by
  induction n generalizing P L with
  | zero => simp
  | succ k ih =>
    have hd : X-1 ∣ L * P.comp (X^N) := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
    have hu : eval 1 (L * P.comp (X^N))=0 := by
      exact (dvd_iff_isRoot (a:=1) (p:=L * P.comp (X^N))).mp (by simpa only [map_one] using hd)
    rw [eval_mul,eval_comp,eval_pow,eval_X,one_pow] at hu
    obtain ⟨Q,hQ⟩ : X-1 ∣ P := by
      simpa only [map_one] using
        (dvd_iff_isRoot.mpr (show IsRoot P (1:ℤ) from (mul_eq_zero.mp hu).resolve_left hl))
    let G := ∑ r ∈ range N, (X:ℤ[X])^r
    have g : eval 1 G ≠ 0 := by simp [G,eval_finsetSum,hn.ne']
    have hz : X-1 ≠ (0:ℤ[X]) := by simpa using X_sub_C_ne_zero (1:ℤ)
    rw [hQ,mul_comp,sub_comp,X_comp,one_comp,← geom_sum_mul,pow_succ'] at h
    rw [show L*(G*(X-1)*Q.comp (X^N))=(X-1)*(L*G*Q.comp (X^N)) by ring] at h
    have h' := (mul_dvd_mul_iff_left hz).mp h
    rw [hQ,pow_succ']
    exact mul_dvd_mul_left _ (ih (by rw [eval_mul];exact mul_ne_zero hl g) h')

def wronskian (N j i : ℕ) :=
  forward N j (i+1)*backward N j i - forward N j i*backward N j (i+1)

theorem wronskian_dvd (hj : 0<j) (hn : j<N) (i : ℕ) :
    (X-1)^(2*i+1) ∣ wronskian N j i := by
  apply transfer_pow (N:=N) (L:=X^j) (hj.trans hn) (by simp)
  have eq : X^j * (wronskian N j i).comp (X^N) =
      residual N j (i+1) * (backward N j i).comp (X^N) -
      residual N j i * (backward N j (i+1)).comp (X^N) := by
    rw [wronskian,sub_comp,mul_comp,mul_comp,residual,residual]
    ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : 2*i+1≤2*(i+1)+1)).trans
    (residual_dvd hj hn (i+1))) _) (dvd_mul_of_dvd_left (residual_dvd hj hn i) _)

theorem forward_limit (N j i : ℕ) : (forward N j i).natDegree ≤ i := by
  unfold forward
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk;rw [C_mul_X_pow_eq_monomial]
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hk))

theorem backward_limit (N j i : ℕ) : (backward N j i).natDegree ≤ i := by
  unfold backward
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk;rw [C_mul_X_pow_eq_monomial]
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hk))

theorem wronskian_limit (N j i : ℕ) : (wronskian N j i).natDegree ≤ 2*i+1 := by
  unfold wronskian
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := forward_limit N j (i+1)
    have := backward_limit N j i
    omega
  · refine natDegree_mul_le.trans ?_
    have := forward_limit N j i
    have := backward_limit N j (i+1)
    omega

end
end ABC3.Interpolation

