import ABC3.Interpolation

open Finset Polynomial
namespace ABC3.Interpolation
noncomputable section

def denom (s : Finset ℕ) (x : ℕ) : ℤ := ∏ y ∈ s.erase x, ((x:ℤ)-y)
def scale (s : Finset ℕ) : ℤ := ∏ x ∈ s, denom s x
def coeffs (s : Finset ℕ) (x : ℕ) : ℤ := ∏ y ∈ s.erase x, denom s y

theorem denom_ne (s : Finset ℕ) (x : ℕ) : denom s x ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro y hy
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hy).1.symm)

theorem scale_ne (s : Finset ℕ) : scale s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x _ => denom_ne s x

theorem weights_canonical (s : Finset ℕ) : weights s (coeffs s) (scale s) :=
  fun _ h => s.prod_erase_mul (denom s) h

def nodes (N j i : ℕ) :=
  ((range (i+1)).image (fun k => N*k)) ∪ ((range (i+1)).image (fun k => N*k+j))

theorem count_nodes {N j : ℕ} (i : ℕ) (hj : 0 < j) (hn : j < N) :
    (nodes N j i).card = 2*i+1+1 := by
  have inj : Function.Injective (fun k : ℕ => N*k) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left (hj.trans hn) e
  have inj' : Function.Injective (fun k : ℕ => N*k+j) :=
    fun _ _ e => inj (Nat.add_right_cancel e)
  unfold nodes
  rw [card_union_of_disjoint,card_image_iff.mpr inj.injOn,
    card_image_iff.mpr inj'.injOn,card_range]
  · omega
  apply disjoint_left.mpr
  intro x h1 h2
  obtain ⟨a,_,rfl⟩ := mem_image.mp h1
  obtain ⟨b,_,e⟩ := mem_image.mp h2
  have v := congrArg (· % N) e
  rw [Nat.add_mod,Nat.mul_mod_right,Nat.mul_mod_right,zero_add,Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hn] at v
  omega

theorem reflect {N j i x : ℕ} (hx : x ∈ nodes N j i) :
    x ≤ N*i+j ∧ N*i+j-x ∈ nodes N j i := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have he : a ≤ i := Nat.le_of_lt_succ (mem_range.mp ha)
    have := Nat.mul_le_mul_left N he
    exact ⟨by omega,mem_union_right _ (mem_image.mpr
      ⟨i-a,mem_range.mpr (by omega),by rw [Nat.mul_sub];omega⟩)⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have he : a ≤ i := Nat.le_of_lt_succ (mem_range.mp ha)
    have := Nat.mul_le_mul_left N he
    exact ⟨by omega,mem_union_left _ (mem_image.mpr
      ⟨i-a,mem_range.mpr (by omega),by rw [Nat.mul_sub];omega⟩)⟩

theorem reflected_weight {N j i x : ℕ} (hj : 0 < j) (hn : j < N)
    (hx : x ∈ nodes N j i) :
    coeffs (nodes N j i) (N*i+j-x) = -coeffs (nodes N j i) x := by
  let s := nodes N j i
  let b := N*i+j
  have e : denom s x = ∏ y ∈ s.erase (b-x), (-1:ℤ) * ((↑(b-x):ℤ)-y) := by
    refine prod_bij (fun y _ => b-y) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      have hy' : y ≤ b := (reflect h).1
      have hx' : x ≤ b := (reflect hx).1
      exact mem_erase.mpr ⟨by dsimp;omega,(reflect h).2⟩
    · intro u hu v hv eq
      have hu' : u ≤ b := (reflect (mem_erase.mp hu).2).1
      have hv' : v ≤ b := (reflect (mem_erase.mp hv).2).1
      omega
    · intro y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      have hy' : y ≤ b := (reflect h).1
      have hx' : x ≤ b := (reflect hx).1
      exact ⟨b-y,mem_erase.mpr ⟨by omega,(reflect h).2⟩,by omega⟩
    · intro y hy
      have hy' : y ≤ b := (reflect (mem_erase.mp hy).2).1
      have hx' : x ≤ b := (reflect hx).1
      simp only [Nat.cast_sub hx',Nat.cast_sub hy']
      ring
  have refl : b-x ∈ s := (reflect hx).2
  have card : s.card = 2*i+1+1 := count_nodes i hj hn
  rw [prod_mul_distrib,prod_const,card_erase_of_mem refl,card,Nat.add_sub_cancel,
    pow_succ,pow_mul] at e
  norm_num at e
  have hd : denom s x = -denom s (b-x) := e
  have left : coeffs s x * denom s x = scale s := weights_canonical s _ hx
  have right : coeffs s (b-x) * denom s (b-x) = scale s := weights_canonical s _ refl
  rw [hd, mul_neg] at left
  apply mul_right_cancel₀ (denom_ne s (b-x))
  change coeffs s (b-x) * denom s (b-x) = -coeffs s x * denom s (b-x)
  rw [right, neg_mul,left]

theorem exact_cyclic {N j : ℕ} (i : ℕ) (hj : 0 < j) (hn : j < N) :
    let s := nodes N j i
    let f := taylor 1 (mark s (coeffs s))
    (∀ k < 2*i+1, f.coeff k = 0) ∧ f.coeff (2*i+1) ≠ 0 := by
  intro s f
  obtain ⟨van,top⟩ := exact_contact (weights_canonical s) (count_nodes i hj hn)
  refine ⟨van,fun z => scale_ne s ?_⟩
  rw [← top,show (taylor 1 (mark s (coeffs s))).coeff (2*i+1)=0 from z,mul_zero]
end
end ABC3.Interpolation

