import ABC3.TwelveTransfer
namespace ABC3.Twelve.Table
open Interpolation

def part (j : ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => part j m n * (12*((m:ℤ)+1+n)+j)

def choose (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

def numerator (j i k : ℕ) :=
  (choose i k:ℤ)*part (-(j:ℤ)) (i-k) k * part j k (i-k)
def common (j i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.gcd (numerator j i k).natAbs (common j i k)
def compute (j i : ℕ) : List ℕ :=
  let D := common j i (i+1)
  (List.range (i+1)).map fun k => (numerator j i k / (D:ℤ)).natAbs

theorem part_eq (j : ℤ) (n m : ℕ) : part j m n=side 12 j m n := by
  induction n with
  | zero => simp [part,side]
  | succ n ih => unfold side at ih ⊢;rw [part,ih,Finset.prod_range_succ]

theorem numerator_eq {i k : ℕ} (h : k ≤ i) (j : ℕ) :
    numerator j i k=rawA 12 j i k := by
  rw [numerator,choose,← Nat.choose_eq_factorial_div_factorial h,part_eq,part_eq,rawA]
  norm_num

theorem common_eq (j i k : ℕ) (hk : k ≤ i+1) :
    common j i k=(Finset.range k).gcd (fun u => (rawA 12 j i u).natAbs) := by
  induction k with
  | zero => simp [common]
  | succ k ih  => 
    rw [common,ih (by omega),numerator_eq (by omega),Finset.range_add_one,Finset.gcd_insert]
    rfl

theorem count (j i : ℕ) : (compute j i).length=i+1 := by simp [compute]

def val (row : List ℕ) (k : ℕ) := row[k]?.getD 0

theorem compute_val {j i k : ℕ} (hj : 0 < j) (hn : j < 12) (hk : k ≤ i) :
    (val (compute j i) k:ℤ) = coeff j i k := by
  simp only [compute,val,List.getElem?_map,List.getElem?_range (show k < i+1 by omega),
    Option.map_some,Option.getD_some,common_eq _ _ _ le_rfl,numerator_eq hk,
    Int.natCast_natAbs]
  exact abs_of_pos (coeff_pos hj hn hk)

def listed (j i : ℕ) : Prop := j∈([1,5]:List ℕ) ∧ i ≤ Profile.first.depth j

theorem strip_listed (P : Profile) {d : Strip} (h : d∈P.all) : listed d.j d.i := by
  have a : P.all.all (fun u => decide (u.i ≤ Profile.first.depth u.j)) := by
    cases P  <;>  decide +kernel
  exact ⟨(P.band_info _ h).2.2.1,of_decide_eq_true (List.all_eq_true.mp a _ h)⟩

theorem range {j i : ℕ} (h : listed j i) : 0 < j ∧ j < 12 := by
  have b := h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  omega

end ABC3.Twelve.Table

namespace ABC3.Twelve.Table
variable {R : Type} [CommSemiring R] {j i k : ℕ}

def eval (x y : R) : List ℕ → R
  | [] => 0
  | a::q => (a:R)*y^q.length+x*eval x y q

theorem expand (x y : R) (q : List ℕ) :
    eval x y q = ∑ k ∈ Finset.range q.length, (val q k:R)*x^k*y^(q.length-1-k) := by
  induction q with
  | nil => simp [eval]
  | cons a q ih =>
    rw [eval,ih,List.length_cons,Finset.sum_range_succ',add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,mul_one,Finset.mul_sum]
    rw [show val (a::q) 0=a by rfl]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [show val (a::q) (k+1)=val q k by rfl,show q.length-(k+1)=q.length-1-k by omega,pow_succ]
    ring

theorem reverse (x y : R) (q : List ℕ) : eval x y q.reverse=eval y x q := by
  rw [expand,expand,List.length_reverse,← Finset.sum_range_reflect
    (fun k => (val q k:R)*y^k*x^(q.length-1-k))]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [val,List.getElem?_reverse hk,show q.length-1-(q.length-1-k)=k by omega]
  unfold val;ring

theorem scale (x y z : R) (q : List ℕ) :
    eval (x*z) (y*z) q=eval x y q*z^(q.length-1) := by
  rw [expand,expand,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [mul_pow,mul_pow,show z^(q.length-1)=z^k*z^(q.length-1-k) by rw [← pow_add];congr;omega]
  ring

theorem eval_map {S : Type} [CommSemiring S] (φ : R →+* S) (x y : R) (q : List ℕ) :
    φ (eval x y q)=eval (φ x) (φ y) q := by
  induction q with
  | nil => simp [eval]
  | cons a q ih => rw [eval,eval,map_add,map_mul,map_mul,ih,map_pow,map_natCast]

theorem eval_cast (x y : ℕ) (q : List ℕ) : (↑(eval x y q:ℕ):R)=eval (x:R) (y:R) q :=
  eval_map (Nat.castRingHom R) x y q

theorem eval_mono (q : List ℕ) {x y a b : ℝ}
    (hx : 0≤x) (hy : 0≤y) (h₁ : x≤a) (h₂ : y≤b) :
    eval x y q ≤ eval a b q := by
  rw [expand,expand]
  refine Finset.sum_le_sum ?_
  intro k _
  have := hx.trans h₁
  gcongr

theorem eval_nonneg (q : List ℕ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0 ≤ eval x y q := by
  rw [expand]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem eval_eq {E : Type} [Field E] (h : listed j i) (x y : E) :
    eval x y (compute j i) = hom j i x y := by
  rw [expand,count,Nat.add_sub_cancel,hom]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [← compute_val (range h).1 (range h).2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
    Int.cast_natCast]

end ABC3.Twelve.Table

namespace ABC3.Twelve.Table
variable {j i k : ℕ}

def row := compute

theorem row_eq (_h : listed j i) : row j i=compute j i := rfl

theorem row_length (h : listed j i) : (row j i).length = i+1 := by rw [row_eq h,count]

theorem row_val (h : listed j i) (hk : k ≤ i) : (val (row j i) k:ℤ)=coeff j i k := by
  rw [row_eq h,compute_val (range h).1 (range h).2 hk]

theorem row_hom {E : Type} [Field E] (h : listed j i) (x y : E) :
    eval x y (row j i) = hom j i x y := by rw [row_eq h,eval_eq h]

theorem row_reverse {E : Type} [Field E] (h : listed j i) (x y : E) :
    eval x y (row j i).reverse = hom j i y x := by rw [reverse,row_hom h]

def check (f : ℕ → ℕ → Bool) (j : ℕ) :=
  (List.range (Profile.first.depth j + 1)).all (f j)

theorem check_at {f : ℕ → ℕ → Bool} (h : listed j i)
    (a : check f 1) (b : check f 5) :
    f j i := by
  have q := h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  have g : check f j := by rcases q with rfl|rfl <;> assumption
  exact List.all_eq_true.mp g _ (List.mem_range.mpr (Nat.lt_succ_of_le h.2))

end ABC3.Twelve.Table

