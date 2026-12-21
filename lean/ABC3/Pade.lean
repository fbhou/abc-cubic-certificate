import ABC3.Differences
open Finset Polynomial

namespace ABC3.Interpolation
noncomputable section

def rawA (N j i k : ℕ) : ℤ :=
  (i.choose k : ℤ) * side N (-(j:ℤ)) (i-k) k * side N j k (i-k)

def numerator (N j i : ℕ) : ℤ :=
  (N:ℤ)^i * i.factorial * j * side N (-(j:ℤ)) 0 i * side N j 0 i

variable {N j i k : ℕ}

theorem positive_denom (hj : 0 < j) (hn : j < N) (i k : ℕ) :
    denom (nodes N j i) (N*k+j) =
      (∏ r ∈ range (i+1), (difference N k r+j)) *
      (∏ r ∈ (range (i+1)).erase k, difference N k r) := by
  let g := fun z : ℕ => N*z
  let f := fun z : ℕ => N*z+j
  have inj : Function.Injective g :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (hj.trans hn) h
  have inj' : Function.Injective f := fun _ _ h => inj (Nat.add_right_cancel h)
  have sep (a b : ℕ) : f b ≠ g a := by
    intro h
    have v := congrArg (· % N) h
    simp only [f,g,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_eq_of_lt hn] at v
    omega
  have notin : f k ∉ (range (i+1)).image g := by
    intro he
    obtain ⟨a,_,h⟩ := mem_image.mp he
    exact sep a k h.symm
  have dis : Disjoint ((range (i+1)).image g) (((range (i+1)).erase k).image f) := by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,h⟩ := mem_image.mp h2
    exact sep a b h
  change (∏ y ∈ ((range (i+1)).image g ∪ (range (i+1)).image f).erase (f k),
    ((f k:ℤ)-y)) = _
  rw [erase_union_distrib,erase_eq_of_notMem notin,← image_erase inj',
      prod_union dis,prod_image inj.injOn,prod_image inj'.injOn]
  congr 1 <;> apply prod_congr rfl <;> intro a _ <;>
    simp only [difference,f,g,Nat.cast_add,Nat.cast_mul] <;> ring

theorem raw_formula (hj : 0 < j) (hn : j < N) (h : k ≤ i) :
    rawA N j i k * denom (nodes N j i) (N*k+j) = numerator N j i := by
  have e : (i.choose k : ℤ)* k.factorial * (i-k).factorial = (i.factorial:ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have p : (-1:ℤ)^(i-k)*(-1:ℤ)^(i-k) = 1 := by
    rw [← mul_pow];norm_num
  have a := side_join N (j:ℤ) h
  have b := side_join N (-(j:ℤ)) (show i-k ≤ i by omega)
  rw [show i-(i-k)=k by omega] at b
  rw [rawA,numerator,positive_denom hj hn,cross N j h,diag N h,← e,← a,← b]
  calc
    _ = ((-1:ℤ)^(i-k)*(-1:ℤ)^(i-k)) *
      ((N:ℤ)^i * (↑(i.choose k) * ↑k.factorial * ↑(i-k).factorial) * j *
        (side N (-(j:ℤ)) 0 (i-k)*side N (-(j:ℤ)) (i-k) k) *
        (side N j 0 k*side N j k (i-k))) := by ring
    _ = _ := by rw [p,one_mul]

theorem denom_reflect (hj : 0 < j) (hn : j < N) {x : ℕ} (hx : x ∈ nodes N j i) :
    denom (nodes N j i) (N*i+j-x) = -denom (nodes N j i) x := by
  let s := nodes N j i
  have a : coeffs s x * denom s x = scale s := weights_canonical s x hx
  have b : coeffs s (N*i+j-x) * denom s (N*i+j-x) = scale s :=
    weights_canonical s _ (reflect hx).2
  have nz : coeffs s x ≠ 0 := left_ne_zero_of_mul (a.symm ▸ scale_ne s)
  rw [show coeffs s (N*i+j-x) = -coeffs s x from reflected_weight hj hn hx,neg_mul] at b
  apply mul_left_cancel₀ nz
  change coeffs s x * denom s (N*i+j-x) = coeffs s x * -denom s x
  rw [mul_neg,a]
  exact neg_eq_iff_eq_neg.mp b

def signed (N j i x : ℕ) : ℤ :=
  if x%N=0 then -rawA N j i (i-x/N) else rawA N j i (x/N)

theorem signed_weights (hj : 0 < j) (hn : j < N) (i : ℕ) :
    weights (nodes N j i) (signed N j i) (numerator N j i) := by
  intro x hx
  have hN := hj.trans hn
  change signed N j i x * denom (nodes N j i) x = _
  rcases mem_union.mp hx with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    have hh : r ≤ i := Nat.le_of_lt_succ (mem_range.mp hr)
    have eq : N*i+j-N*r=N*(i-r)+j := by
      have := Nat.mul_le_mul_left N hh
      rw [Nat.mul_sub];omega
    have den := denom_reflect hj hn hx
    rw [eq] at den
    rw [signed,Nat.mul_mod_right,ite_eq_left rfl,Nat.mul_div_cancel_left _ hN,neg_mul,← mul_neg,← den]
    exact raw_formula hj hn (by omega)
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    have e : (N*r+j)%N=j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hn]
    have f : (N*r+j)/N=r := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hn,zero_add]
    rw [signed,e,ite_eq_right hj.ne',f]
    exact raw_formula hj hn (Nat.le_of_lt_succ (mem_range.mp hr))

theorem pade_contact (hj : 0 < j) (hn : j < N) (i : ℕ) :
    let F := taylor 1 (mark (nodes N j i) (signed N j i))
    (∀ k < 2*i+1, F.coeff k = 0) ∧
    ((2*i+1).factorial:ℤ)*F.coeff (2*i+1) = numerator N j i ∧
    (∀ k, numerator N j i ∣ (k.factorial:ℤ)*F.coeff k) := by
  have h := signed_weights hj hn i
  have h' := exact_contact h (count_nodes i hj hn)
  exact ⟨h'.1,h'.2,divisibility h⟩

end
end ABC3.Interpolation

