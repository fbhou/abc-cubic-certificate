import ABC3.TwelveTable
namespace ABC3.Twelve.Horner

abbrev Poly := List ℤ
def value (x : ℝ) : Poly → ℝ
 | [] => 0
 | a::as => a+x*value x as

def scale (m : ℤ) (p : Poly) := p.map (m*·)
def add : Poly → Poly → Poly
 | [], q => q
 | p, [] => p
 | a::p,b::q => (a+b)::add p q
def neg (p : Poly) := scale (-1) p
def sub (p q : Poly) := add p (neg q)
def mulX (p : Poly) := (0:ℤ)::p
def inc (a : ℤ) (p : Poly) := add [a] p
def linear (a b : ℤ) (p : Poly) := add (scale a p) (mulX (scale b p))

@[simp] theorem v_scale (x : ℝ) (a : ℤ) (p : Poly) :
    value x (scale a p)=a*value x p := by
  unfold scale
  induction p with
  | nil => simp [value]
  | cons b p ih => rw [List.map_cons,value,value,ih,Int.cast_mul];ring

@[simp] theorem v_add (x : ℝ) (p q : Poly) :
    value x (add p q) = value x p+value x q := by
  induction p generalizing q with
  | nil => simp [value,add]
  | cons b p ih =>
    cases q with
    | nil => simp [value,add]
    | cons c q => rw [add,value,value,value,ih,Int.cast_add];ring

@[simp] theorem v_neg (x : ℝ) (p : Poly) :
    value x (neg p) = -value x p := by simp [neg]
@[simp] theorem v_sub (x : ℝ) (p q : Poly) :
    value x (sub p q) = value x p-value x q := by simp [sub,sub_eq_add_neg]
@[simp] theorem v_mulX (x : ℝ) (p : Poly) :
    value x (mulX p) = x*value x p := by simp [mulX,value]
@[simp] theorem v_inc (x : ℝ) (a : ℤ) (p : Poly) :
    value x (inc a p) = a+value x p := by simp [inc,value]
@[simp] theorem v_linear (x : ℝ) (a b : ℤ) (p : Poly) :
    value x (linear a b p) = (a+b*x)*value x p := by simp [linear];ring

def weights : ℕ → Poly → Poly
 | _, [] => []
 | m, a::p => (m*a)::weights (m+1) p
def diff (p : Poly) := weights 1 p.tail

theorem weights_eq (m : ℕ) (p : Poly) (x : ℝ) :
    value x (weights m p)=m*value x p + x*value x (diff p) := by
  induction p generalizing m with
  | nil => simp [diff,weights,value]
  | cons a p ih =>
    rw [weights,value,value,ih]
    have e : diff (a::p)=weights 1 p := rfl
    rw [e,ih 1];push_cast;ring

theorem derivative (p : Poly) (x : ℝ) :
    HasDerivAt (fun z => value z p) (value x (diff p)) x := by
  induction p with
  | nil => simpa only [diff,weights,List.tail_nil,value] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have e : diff (a::p)=weights 1 p := rfl
    rw [e,weights_eq]
    convert (hasDerivAt_const x (a:ℝ)).add ((hasDerivAt_id' x).mul ih) using 1
    · rfl
    · simp

def zero (p : Poly) := p.all (fun a => decide (a=0))
def positive (p : Poly) := p.all (fun a => decide (0≤a))

theorem vanish {p : Poly} (h : zero p) (x : ℝ) : value x p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [zero,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [value,h.1,ih h.2]

theorem increasing {p : Poly} (h : positive p) {x y : ℝ} (a : 0≤x) (b : x≤y) :
    0 ≤ value x p ∧ value x p ≤ value y p := by
  induction p with
  | nil => simp [value]
  | cons z p ih =>
    simp only [positive,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨f,g⟩ := ih h.2
    rw [value,value]
    exact ⟨add_nonneg (by exact_mod_cast h.1) (mul_nonneg a f),
      add_le_add le_rfl (mul_le_mul b g f (a.trans b))⟩

end ABC3.Twelve.Horner

namespace ABC3.Twelve.Horner
def jacobiPair : List ℕ → Poly × Poly
  | [] => ([],[1])
  | a::r =>
    let w := jacobiPair r
    (sub (scale a w.2) (mulX w.1),linear 1 (-1) w.2)

def jacobi (r : List ℕ) := (jacobiPair r).1

theorem jpair (r : List ℕ) (x : ℝ) :
    value x (jacobiPair r).1=Table.eval (-x) (1-x) r ∧
    value x (jacobiPair r).2=(1-x)^r.length := by
  induction r with
  | nil => simp [jacobiPair,value,Table.eval]
  | cons a r ih =>
    rw [jacobiPair,Table.eval]
    simp only [v_sub,v_scale,v_mulX,v_linear,ih.1,ih.2,List.length_cons]
    push_cast
    constructor <;> ring

def ode (k : ℕ) (j : ℤ) (p : Poly) :=
  add (mulX (linear 12 (-12) (diff (diff p))))
    (add (linear (12+j) (-24) (diff p)) (scale (12*k) p))

theorem equation {k : ℕ} {j : ℤ} {p : Poly} (h : zero (ode k j p)) (x : ℝ) :
    x*(1-x)*value x (diff (diff p))+(1+(j:ℝ)/12-2*x)*value x (diff p)+
      k*value x p=0 := by
  have u := vanish h x
  simp only [ode,v_add,v_linear,v_mulX,v_scale] at u
  push_cast at u
  linarith only [u]

noncomputable def E (k : ℕ) (p : Poly) (x : ℝ) :=
  ABC3.Jacobi.energy k (fun z => value z p) (fun z => value z (diff p)) x

theorem jbound {r : List ℕ} {a b x : ℝ} {k : ℕ} {j : ℤ} (hk : 0<k)
    (h : zero (ode k j (jacobi r))) (ha : 0 ≤ a) (hb : b≤1) (u : a≤x) (w : x≤b) :
    (Table.eval (-x) (1-x) r)^2 ≤ max (E k (jacobi r) a) (E k (jacobi r) b) / k := by
  rw [le_div_iff₀ (by positivity),mul_comm,← (jpair r x).1]
  exact ABC3.Jacobi.endpoints (derivative (jacobi r)) (derivative (diff (jacobi r)))
    (equation h) ha hb ⟨u,w⟩

/-- For |z|=1, compute Re P(z), Re (z P(z)), and |P(z)|² as integer
polynomials in 1 + Re z. Only three registers of coefficients are needed. -/
def circle : List ℕ → Poly × Poly × Poly
  | [] => ([],[],[])
  | a::r =>
    let u := circle r
    (inc a u.2.1,sub (linear (-1) 1 (inc a (scale 2 u.2.1))) u.1,
      inc (a*a:ℤ) (add (scale (2*a) u.2.1) u.2.2))

def square (r : List ℕ) := (circle r).2.2

theorem complex_step {z : ℂ} (hz : ‖z‖=1) (m : ℕ) (w : ℂ) :
    (z*(m+z*w)).re = z.re*((m:ℝ)+2*(z*w).re)-w.re ∧
    ‖(m:ℂ)+z*w‖^2 = (m:ℝ)*m+2*m*(z*w).re+‖w‖^2 := by
  have u : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im]
  constructor
  · linear_combination -w.re*u
  · linear_combination (w.re^2+w.im^2)*u

theorem circle_eq {z : ℂ} (hz : ‖z‖=1) (r : List ℕ) :
    value (1+z.re) (circle r).1=(Table.eval z 1 r).re ∧
    value (1+z.re) (circle r).2.1=(z*Table.eval z 1 r).re ∧
    value (1+z.re) (circle r).2.2=‖Table.eval z 1 r‖^2 := by
  induction r with
  | nil => simp [circle,value,Table.eval]
  | cons m r ih =>
    have f := complex_step hz m (Table.eval z 1 r)
    rw [circle,Table.eval]
    simp only [one_pow,mul_one,v_inc,v_add,v_scale,v_linear,v_sub,ih.1,ih.2.1,ih.2.2,
      Complex.add_re,Complex.natCast_re,f.1,f.2]
    push_cast
    constructor
    · rfl
    · constructor <;> ring

theorem norm_eq {z : ℂ} (hz : ‖z‖=1) (r : List ℕ) :
    ‖Table.eval z 1 r‖^2 = value (1+z.re) (square r) := (circle_eq hz r).2.2.symm

def checkAll (j i : ℕ) : Bool :=
  let q := Table.row j i
  let k := i*(i+1)
  zero (ode k j (jacobi q)) && zero (ode k (-(j:ℤ)) (jacobi q.reverse)) &&
    positive (square q)

end ABC3.Twelve.Horner

namespace ABC3.Twelve.Horner
open Polynomial
variable {p q : Poly}

@[simp] theorem len_add (p q : Poly) : (add p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => rw [add,List.length_cons,ih,List.length_cons,List.length_cons];omega

@[simp] theorem len_scale (a : ℤ) (p : Poly) : (scale a p).length=p.length := by simp [scale]
@[simp] theorem len_neg (p : Poly) : (neg p).length=p.length := by simp [neg]
@[simp] theorem len_sub (p q : Poly) : (sub p q).length=max p.length q.length := by simp [sub]
@[simp] theorem len_inc (a : ℤ) (p : Poly) : (inc a p).length=max 1 p.length := by simp [inc]
@[simp] theorem len_mulX (p : Poly) : (mulX p).length=p.length+1 := rfl
@[simp] theorem len_linear (a b : ℤ) (p : Poly) : (linear a b p).length=p.length+1 := by
  simp [linear]

theorem jacobi_len (r : List ℕ) :
    (jacobiPair r).1.length=r.length ∧ (jacobiPair r).2.length=r.length+1 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a r ih => simp [jacobiPair,ih.1,ih.2]

theorem circle_len (r : List ℕ) :
    (circle r).1.length=r.length ∧ (circle r).2.2.length=r.length ∧
      max 1 (circle r).2.1.length=r.length+1 := by
  induction r with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a r ih =>
    simp only [circle,len_inc,len_linear,len_sub,len_scale,len_add,List.length_cons]
    omega

noncomputable def polynomial : Poly → ℝ[X]
 | [] => 0
 | a::p => C (a:ℝ) + X*polynomial p

theorem eval_poly (p : Poly) (x : ℝ) : (polynomial p).eval x=value x p := by
  induction p <;> simp_all [polynomial,value]

theorem degree_poly (p : Poly) : (polynomial p).natDegree≤p.length := by
  induction p with
  | nil => simp [polynomial]
  | cons a p ih =>
    rw [polynomial,List.length_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      rw [natDegree_X];omega

theorem poly_inj (len : p.length=q.length) (h : polynomial p=polynomial q) : p=q := by
  induction p generalizing q with
  | nil => symm;exact List.eq_nil_of_length_eq_zero len.symm
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons b q =>
      rw [polynomial,polynomial] at h
      have c := congrArg (fun z : ℝ[X] => z.eval 0) h
      simp only [eval_add,eval_mul,eval_C,eval_X,zero_mul,add_zero] at c
      have u : a=b := by exact_mod_cast c
      subst b
      have m := mul_left_cancel₀ (X_ne_zero (R:=ℝ)) (add_left_cancel h)
      rw [ih (by simpa using len) m]

/-- Full interpolation at more points than the degree. -/
theorem table_eq (len : p.length=q.length)
    (h : ∀ m : ℕ, m≤p.length → value m p=value m q) : p=q := by
  apply poly_inj len
  refine eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun i : Fin (p.length+1) => (i.val:ℝ)) ?_ ?_ ?_
  · exact fun a b ab => Fin.ext (Nat.cast_injective ab)
  · intro i;rw [eval_poly,eval_poly];exact h _ (by omega)
  · have a := degree_poly p
    have b := degree_poly q
    rw [Fintype.card_fin];omega

def evaluate (x : ℤ) : Poly → ℤ
  | [] => 0
  | a::r => a+x*evaluate x r

theorem evaluate_eq (p : Poly) (x : ℤ) : value x p=(evaluate x p:ℝ) := by
  induction p <;> simp_all [value,evaluate]

end ABC3.Twelve.Horner

namespace ABC3.Twelve.Horner

def normPoint (x : ℤ) : List ℕ → ℤ × ℤ × ℤ
  | [] => (0,0,0)
  | a::r =>
    let g := normPoint x r
    (a+g.2.1,(x-1)*(a+2*g.2.1)-g.1,a*a+2*a*g.2.1+g.2.2)

theorem circle_value (r : List ℕ) (x : ℤ) :
    value x (circle r).1=((normPoint x r).1:ℝ) ∧
    value x (circle r).2.1=((normPoint x r).2.1:ℝ) ∧
    value x (circle r).2.2=((normPoint x r).2.2:ℝ) := by
  induction r with
  | nil => simp [value,circle,normPoint]
  | cons a r ih =>
    rw [circle,normPoint]
    simp only [v_inc,v_sub,v_scale,v_add,v_linear,ih.1,ih.2.1,ih.2.2]
    push_cast
    exact ⟨rfl,by ring,by ring⟩

def jacTest (r : List ℕ) (p : Poly) :=
  decide (p.length=r.length) &&
  (List.range (r.length+1)).all (fun k => decide (evaluate k p=Table.eval (-(k:ℤ)) (1-k) r))

def circleTest (r : List ℕ) (p : Poly) :=
  decide (p.length=r.length) &&
  (List.range (r.length+1)).all (fun k => decide (evaluate k p=(normPoint k r).2.2))

theorem jacTest_eq {p : Poly} {r : List ℕ} (h : jacTest r p) : p=jacobi r := by
  simp only [jacTest,Bool.and_eq_true,decide_eq_true_eq] at h
  apply table_eq (by rw [h.1,jacobi,(jacobi_len r).1])
  intro m hm
  rw [h.1] at hm
  have w : evaluate m p=Table.eval (-(m:ℤ)) (1-m) r :=
    of_decide_eq_true (List.all_eq_true.mp h.2 m (List.mem_range.mpr (Nat.lt_succ_of_le hm)))
  rw [← Int.cast_natCast,evaluate_eq,w,jacobi,(jpair _ _).1]
  simpa only [Int.coe_castRingHom,Int.cast_sub,Int.cast_neg,Int.cast_one]
    using Table.eval_map (Int.castRingHom ℝ) (-(m:ℤ)) (1-m) r

theorem circleTest_eq {p : Poly} {r : List ℕ} (h : circleTest r p) : p=square r := by
  simp only [circleTest,Bool.and_eq_true,decide_eq_true_eq] at h
  apply table_eq (by rw [h.1,square,(circle_len r).2.1])
  intro m hm
  rw [h.1] at hm
  have w : evaluate m p=(normPoint m r).2.2 :=
    of_decide_eq_true (List.all_eq_true.mp h.2 m (List.mem_range.mpr (Nat.lt_succ_of_le hm)))
  rw [← Int.cast_natCast,evaluate_eq,w,square,(circle_value _ _).2.2]

structure Expansion where
  plus : Poly
  minus : Poly
  sq : Poly

def verify (j i : ℕ) (p : Expansion) :=
  let q := Table.row j i
  let k := i*(i+1)
  jacTest q p.plus && jacTest q.reverse p.minus && circleTest q p.sq &&
    zero (ode k j p.plus) && zero (ode k (-(j:ℤ)) p.minus) && positive p.sq

structure Valid (j i : ℕ) (p : Expansion) : Prop where
  plus : p.plus=jacobi (Table.row j i)
  minus : p.minus=jacobi (Table.row j i).reverse
  sq : p.sq=square (Table.row j i)
  eqn₁ : zero (ode (i*(i+1)) j p.plus)
  eqn₂ : zero (ode (i*(i+1)) (-(j:ℤ)) p.minus)
  pos : positive p.sq

theorem result {j i : ℕ} {p : Expansion} (h : verify j i p) : Valid j i p := by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨jacTest_eq a,jacTest_eq b,circleTest_eq c,d,e,f⟩

end ABC3.Twelve.Horner

namespace ABC3.Twelve.Horner
variable {p : Poly} {n d i j : ℕ} {x : ℝ}

/-- Evaluate d^length times the polynomial at n/d. The extra power of
d gives a uniform formula for the empty list. -/
def packed (n d : ℕ) : Poly → ℤ
  | [] => 0
  | a::q => a*(d:ℤ)^(q.length+1) + n * packed n d q

theorem packed_eq (n : ℕ) (hd : 0<d) (p : Poly) :
    (packed n d p:ℝ)=value (n/d) p * (d:ℝ)^p.length := by
  induction p with
  | nil => simp [packed,value]
  | cons a p ih =>
    rw [packed,List.length_cons,value,Int.cast_add,Int.cast_mul,Int.cast_mul,ih]
    push_cast
    rw [pow_succ];field_simp

@[simp] theorem weight_len (i : ℕ) (p : Poly) : (weights i p).length=p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a q ih => rw [weights,List.length_cons,List.length_cons,ih]

@[simp] theorem diff_len (p : Poly) : (diff p).length=p.length-1 := by
  simp [diff]

def energy (k n d : ℕ) (p : Poly) : ℤ :=
  k*(packed n d p)^2 + (n:ℤ)*((d:ℤ)-n)*(packed n d (diff p))^2

theorem energy_eq (k n : ℕ) (hd : 0<d) (hp : p.length=i+1) :
    (energy k n d p:ℝ)=E k p (n/d) * ((d:ℝ)^(i+1))^2 := by
  have hm := packed_eq n hd p
  have hn := packed_eq n hd (diff p)
  rw [hp] at hm
  rw [diff_len,hp,Nat.add_sub_cancel] at hn
  unfold energy E ABC3.Jacobi.energy
  push_cast
  rw [hm,hn,pow_succ]
  field_simp;ring

def order (i : ℕ) := max 1 (i*(i+1))
def top (i a b d : ℕ) (p : Poly) :=
  (max (energy (order i) a d p) (energy (order i) b d p)).toNat
def bottom (i d : ℕ) := order i * (d^(i+1))^2

theorem order_pos (i : ℕ) : 0<order i := Nat.succ_le_iff.mp (le_max_left 1 _)
theorem bottom_pos {d : ℕ} (i : ℕ) (hd : 0<d) : 0<bottom i d :=
  Nat.mul_pos (order_pos _) (by positivity)

theorem endpoint {a b : ℕ} (hd : 0<d) (hp : p.length=i+1) :
    max (E (order i) p (a/d)) (E (order i) p (b/d)) / order i ≤
    (top i a b d p:ℝ)/bottom i d := by
  have z : (0:ℝ)<order i := by exact_mod_cast order_pos i
  rw [bottom,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,le_div_iff₀ (by positivity),
    ← mul_assoc,div_mul_cancel₀ _ z.ne',max_mul_of_nonneg _ _ (sq_nonneg _),
    ← energy_eq _ _ hd hp,← energy_eq _ _ hd hp,← Int.cast_max,top]
  exact_mod_cast Int.self_le_toNat _

theorem bound_at {r : List ℕ} {a b : ℕ} {idx : ℤ}
    (len : r.length=i+1) (ep : p=jacobi r)
    (h : zero (ode (i*(i+1)) idx p)) (hd : 0<d)
    (hb : b ≤ d) (u : (a:ℝ)/d ≤ x) (w : x ≤ (b:ℝ)/d) :
    (Table.eval (-x) (1-x) r)^2 ≤ (top i a b d p:ℝ)/bottom i d := by
  have hp : p.length=i+1 := by rw [ep,jacobi,(jacobi_len r).1,len]
  apply le_trans _ (endpoint hd hp)
  by_cases e : i=0
  · subst i
    match r with
    | [] => simp at len
    | [c] =>
      subst p
      simp [order,E,ABC3.Jacobi.energy,jacobi,jacobiPair,diff,weights,
        value,sub,neg,scale,add,mulX,Table.eval]
    | _::_::_ => simp at len
  have pos : 0 < i*(i+1) := Nat.mul_pos (Nat.pos_of_ne_zero e) (by omega)
  rw [order,max_eq_right (show 1 ≤ i*(i+1) from pos),ep]
  rw [ep] at h
  exact jbound pos h (by positivity) (by exact (div_le_one (by positivity)).mpr (by exact_mod_cast hb)) u w

end ABC3.Twelve.Horner

