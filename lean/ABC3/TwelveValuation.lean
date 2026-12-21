import ABC3.TwelveFields

namespace ABC3.Twelve

structure PrimeVal (E : Type) [Field E] (p : ℕ) where
  ν : AddValuation E (WithTop ℚ)
  prime : p.Prime
  norm : ν p = ((1:ℚ):WithTop ℚ)

namespace PrimeVal
variable {E : Type} [Field E] {p : ℕ} (V : PrimeVal E p)
  {x y : E} {s t : ℚ}

def At (V : PrimeVal E p) (s : ℚ) (x : E) := (s:WithTop ℚ) ≤ V.ν x

@[simp] theorem zero : V.ν 0 = ⊤ := V.ν.map_zero
@[simp] theorem one : V.ν 1 = 0 := V.ν.map_one
@[simp] theorem neg (x : E) : V.ν (-x) = V.ν x := V.ν.map_neg _
include V in
theorem pos : 0 < p := V.prime.pos
theorem nz (h : V.ν x = s) : x ≠ 0 :=
  V.ν.ne_top_iff.mp (h ▸ (WithTop.coe_lt_top s).ne)
theorem exists_val (hx : x ≠ 0) : ∃ s : ℚ, V.ν x = s :=
  (WithTop.ne_top_iff_exists.mp (V.ν.ne_top_iff.mpr hx)).imp fun _ h => h.symm

theorem mul (hx : V.ν x = s) (hy : V.ν y = t) : V.ν (x*y) = ((s+t:ℚ):WithTop ℚ) := by
  rw [V.ν.map_mul,hx,hy,WithTop.coe_add]

theorem pow (hx : V.ν x = s) (k : ℕ) : V.ν (x^k) = ((k*s:ℚ):WithTop ℚ) := by
  rw [V.ν.map_pow,hx,← WithTop.coe_nsmul,nsmul_eq_mul]

theorem root {n : ℕ} (hn : 0 < n) (eq : V.ν (x^n) = s) :
    V.ν x = ((s/n:ℚ):WithTop ℚ) := by
  have hx : x ≠ 0 := fun h => V.nz eq (by rw [h,zero_pow hn.ne'])
  obtain ⟨t,ht⟩ := V.exists_val hx
  rw [V.pow ht] at eq
  rw [ht,WithTop.coe_inj,← WithTop.coe_inj.mp eq]
  field_simp

theorem div (hx : V.ν x = s) (hy : V.ν y = t) : V.ν (x/y) = ((s-t:ℚ):WithTop ℚ) := by
  obtain ⟨u,hu⟩ := V.exists_val (div_ne_zero (V.nz hx) (V.nz hy))
  have e := V.mul hu hy
  rw [div_mul_cancel₀ x (V.nz hy),hx,WithTop.coe_inj] at e
  rw [hu,WithTop.coe_inj,e,add_sub_cancel_right]

theorem inv (hx : V.ν x = s) : V.ν x⁻¹ = ((-s:ℚ):WithTop ℚ) := by
  simpa using V.div (show V.ν 1 = (↑(0:ℚ):WithTop ℚ) by simp) hx

theorem unit (hx : V.ν x = 0) : V.ν x = ((0:ℚ):WithTop ℚ) := by simpa using hx
theorem unit_one : V.ν 1 = ((0:ℚ):WithTop ℚ) := V.unit V.one

theorem nat (n : ℕ) : 0 ≤ V.ν (n:E) := by
  induction n with
  | zero => simp
  | succ n h => rw [Nat.cast_succ];exact V.ν.map_le_add h V.one.ge

theorem int_abs (n : ℤ) : V.ν (n:E) = V.ν (n.natAbs:E) := by
  rcases Int.natAbs_eq n with e|e
  · nth_rw 1 [e];simp
  · nth_rw 1 [e];simp

theorem integer (n : ℤ) : 0 ≤ V.ν (n:E) := by rw [V.int_abs];exact V.nat _

theorem of_coprime {n : ℕ} (h : p.Coprime n) : V.ν (n:E)=0 := by
  have e := Nat.gcd_eq_gcd_ab p n
  rw [h] at e
  have eq : (1:E) = p*((p.gcdA n:E)) + n*((p.gcdB n:E)) := by
    simpa only [Int.cast_natCast,Nat.cast_one,Int.cast_one,Int.cast_mul,Int.cast_add] using congrArg (Int.cast (R:=E)) e
  apply le_antisymm _ (V.nat n)
  by_contra! h'
  have f := V.ν.map_add ((p:E)*((p.gcdA n:E))) ((n:E)*((p.gcdB n:E)))
  rw [← eq,V.one,V.ν.map_mul,V.ν.map_mul,V.norm] at f
  exact f.not_gt (lt_min (add_pos_of_pos_of_nonneg (by norm_cast) (V.integer _))
    (add_pos_of_pos_of_nonneg h' (V.integer _)))

theorem of_not_dvd {n : ℕ} (h : ¬p∣n) : V.ν (n:E)=((0:ℚ):WithTop ℚ) :=
  V.unit (V.of_coprime (V.prime.coprime_iff_not_dvd.mpr h))

theorem nat_order {n : ℕ} (hn : n ≠ 0) : V.ν (n:E) = ((n.factorization p:ℚ):WithTop ℚ) := by
  have u := V.mul (V.pow V.norm (n.factorization p)) (V.of_not_dvd (Nat.not_dvd_ordCompl V.prime hn))
  rwa [← Nat.cast_pow,← Nat.cast_mul,Nat.ordProj_mul_ordCompl_eq_self,mul_one,add_zero] at u

theorem int_order {n : ℤ} (hn : n ≠ 0) :
    V.ν (n:E) = ((n.natAbs.factorization p:ℚ):WithTop ℚ) := by
  rw [V.int_abs,V.nat_order (by simpa)]

theorem abs_unit {n : ℕ} (h : ¬p∣n) : V.ν (n:E)=0 := by simpa using V.of_not_dvd h

theorem of_pow_one {n : ℕ} (hn : 0 < n) (h : x^n=1) :
    V.ν x=((0:ℚ):WithTop ℚ) := by
  simpa using V.root hn (show V.ν (x^n) = ((0:ℚ):WithTop ℚ) by simp [h])

variable {V}
theorem At.add (h : V.At s x) (g : V.At s y) : V.At s (x+y) := V.ν.map_le_add h g
theorem At.sub (h : V.At s x) (g : V.At s y) : V.At s (x-y) := V.ν.map_le_sub h g
theorem At.neg (h : V.At s x) : V.At s (-x) := by unfold At; rw [V.neg];exact h
theorem At.mul (h : V.At s x) (g : V.At t y) : V.At (s+t) (x*y) := by
  unfold At;rw [V.ν.map_mul,WithTop.coe_add];exact add_le_add h g
theorem At.pow (h : V.At s x) (k : ℕ) : V.At (k*s) (x^k) := by
  induction k with
  | zero => simp [At]
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h
theorem At.weaken (h : V.At s x) (le : t ≤ s) : V.At t x := (WithTop.coe_le_coe.mpr le).trans h
theorem At.le (h : V.At s x) (e : V.ν x=t) : s ≤ t := WithTop.coe_le_coe.mp (le_trans h e.le)
theorem At.right (h : V.At s x) (g : V.At 0 y) : V.At s (x*y) := by simpa using h.mul g
theorem At.left (h : V.At s y) (g : V.At 0 x) : V.At s (x*y) := by simpa using g.mul h

end PrimeVal
end ABC3.Twelve

namespace ABC3.Twelve.PrimeVal
open Finset
variable {E : Type} [Field E] {p n : ℕ} (V : PrimeVal E p)
  {x y z : E} {s t d : ℚ}


theorem prod {ι : Type} (S : Finset ι) (f : ι → E) :
    V.ν (∏ i ∈ S, f i) = ∑ i ∈ S, V.ν (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi,V.ν.map_mul,ih,sum_insert hi]

theorem sum_at {ι : Type} (S : Finset ι) (f : ι → E) (h : ∀ i ∈ S, V.At s (f i)) :
    V.At s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [At]
  | insert i S hi ih =>
    rw [sum_insert hi];exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem volte (x y : E) : V.ν (x-y) = V.ν (y-x) := by rw [← V.neg (y-x),neg_sub]

theorem near_pow (hx : V.At 0 x) (hy : V.At 0 y) (h : V.At s (x-y)) (k : ℕ) :
    V.At s (x^k-y^k) := by
  induction k with
  | zero => simp [At]
  | succ k ih =>
    have h' : V.At 0 (x^k) := by simpa only [mul_zero] using hx.pow k
    rw [show x^(k+1)-y^(k+1)=(x-y)*x^k+(x^k-y^k)*y by ring]
    exact (h.right h').add (ih.right hy)

theorem near_one (hx : V.At 0 x) (h : V.At s (x-1)) (k : ℕ) :
    V.At s (x^k-1) := by simpa using V.near_pow hx V.unit_one.ge h k

theorem unit_of_near (h : 0 < V.ν (x-y)) (hy : V.ν y = 0) : V.ν x = 0 := by
  have r : V.ν y < V.ν (x-y) := hy ▸ h
  simpa [hy] using V.ν.map_add_eq_of_lt_right r

theorem simple {k : ℕ} (h : 0 < V.ν (x-1)) (u : ¬p∣k) :
    V.ν (x^k-1) = V.ν (x-1) := by
  by_cases h1 : x=1
  · simp [h1]
  obtain ⟨a,ha⟩ := V.exists_val (sub_ne_zero.mpr h1)
  have g : V.At a ((∑ i ∈ range k, x^i)-(k:E)) := by
    have e : (∑ i ∈ range k, x^i)-(k:E)=∑ i ∈ range k, (x^i-1) := by simp [sum_sub_distrib]
    rw [e]
    exact V.sum_at _ _ (fun i _ => V.near_one (V.unit (V.unit_of_near h V.one)).ge ha.ge i)
  have r := V.unit_of_near (h.trans_le (ha ▸ (show (a:WithTop ℚ) ≤ _ from g))) (V.abs_unit u)
  rw [← geom_sum_mul,V.ν.map_mul,r,zero_add]

theorem tame_sep {k : ℕ} (h : x^k=1) (u : ¬p∣k) (ne : x ≠ 1) :
    V.ν (x-1) = ((0:ℚ):WithTop ℚ) := by
  have hk : 0<k := Nat.pos_of_ne_zero (by intro e;rw [e] at u;exact u (dvd_zero _))
  have hx := V.of_pow_one hk h
  apply le_antisymm _ (V.ν.map_le_sub hx.ge V.unit_one.ge)
  by_contra! hg
  have a := V.simple (by simpa using hg) u
  rw [h,sub_self,V.zero] at a
  exact V.ν.ne_top_iff.mpr (sub_ne_zero.mpr ne) a.symm

theorem factor (h : IsPrimitiveRoot z n) (hn : 0 < n) (x : E) :
    V.ν (x^n-1) = ∑ i ∈ range n, V.ν (x-z^i) := by
  have r := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h hn (one_pow n))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one] at r
  rw [r,V.prod]

theorem p_primitive (h : z^p = 1) (ne : z ≠ 1) (hp : p.Prime) : IsPrimitiveRoot z p := by
  rw [IsPrimitiveRoot.iff hp.pos]
  refine ⟨h,?_⟩
  intro k hk hlt h0
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)
  have e := pow_gcd_eq_one.mpr ⟨h,h0⟩
  rw [cop,pow_one] at e
  exact ne e

theorem p_sep (h : z^p = 1) (ne : z ≠ 1) :
    V.ν (z-1) = ((1/(p-1:ℚ):ℚ):WithTop ℚ) := by
  have hprim := p_primitive h ne V.prime
  have pos := V.pos
  have n := V.prime.one_lt
  let : NeZero p := ⟨pos.ne'⟩
  have hz := V.of_pow_one pos h
  obtain ⟨s,hs⟩ := V.exists_val (sub_ne_zero.mpr ne)
  have all (k : ℕ) (hk : k ∈ range (p-1)) : V.ν (1-z^(k+1))=s := by
    rw [mem_range] at hk
    have cp : (k+1).Coprime p := (V.prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    obtain ⟨r,_,eq⟩ := (hprim.pow_of_coprime (k+1) cp).eq_pow_of_pow_eq_one h
    rw [volte]
    apply le_antisymm _ (V.near_one hz.ge hs.ge _)
    have a := V.of_pow_one pos (hprim.pow_of_coprime (k+1) cp).pow_eq_one
    have b := (hprim.pow_of_coprime (k+1) cp).pow_ne_one_of_pos_of_lt (l:=1) (by decide) n
    rw [pow_one] at b
    obtain ⟨u,hu⟩ := V.exists_val (sub_ne_zero.mpr b)
    have d := V.near_one a.ge hu.ge r
    rw [eq] at d
    rw [hu,← hs];exact d
  have eq : (∏ i ∈ range (p-1), (1-z^(i+1)))=(p:E) := by
    have q : IsPrimitiveRoot z (p-1+1) := by rwa [Nat.sub_add_cancel pos]
    rw [q.prod_one_sub_pow_eq_order,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  have ev := congrArg V.ν eq
  rw [V.norm,V.prod,sum_congr rfl all,sum_const,card_range,← WithTop.coe_nsmul,nsmul_eq_mul,
    WithTop.coe_inj,Nat.cast_sub pos,Nat.cast_one] at ev
  rw [hs,WithTop.coe_inj,eq_div_iff (by exact sub_ne_zero.mpr (by exact_mod_cast n.ne'))]
  rwa [mul_comm]

end ABC3.Twelve.PrimeVal

namespace ABC3.Twelve.PrimeVal
open Finset
variable {E : Type} [Field E] {p n : ℕ} (V : PrimeVal E p)
  {x y z : E} {s t d : ℚ}


theorem at_zero (V : PrimeVal E p) : V.At t 0 := by simp [At]
theorem at_one (V : PrimeVal E p) : V.At 0 1 := V.unit_one.ge

theorem ratio_depth (hy : V.ν y = 0) : V.ν (x/y-1) = V.ν (x-y) := by
  have ne := V.nz (V.unit hy)
  rw [div_sub_one ne,div_eq_mul_inv,V.ν.map_mul,V.inv (V.unit hy)];simp

theorem near_mul (hy : V.ν y=0) : V.ν (x*y) = V.ν x := by rw [V.ν.map_mul,hy,add_zero]

theorem unit_of_power (hn : 0<n) (h : 0<V.ν (x^n-1)) : V.ν x = 0 := by
  simpa using V.root hn (V.unit (V.unit_of_near h V.one))

theorem choose_simple (h : IsPrimitiveRoot z n) (hn : 0<n) (unit : ¬p∣n)
    (hy : V.ν y=0) (spos : 0<s) (hx : V.ν (x^n-y^n)=s) :
    ∃ w : E, w^n=y^n ∧ V.ν (x/w-1)=s := by
  have yp : V.ν (y^n)=0 := by simpa using V.pow (V.unit hy) n
  have b : V.ν ((x/y)^n-1)=s := by rw [div_pow,V.ratio_depth yp,hx]
  have hpos : 0<V.ν ((x/y)^n-1) := by rw [b];exact_mod_cast spos
  have hu := V.unit_of_power hn hpos
  rw [V.factor h hn] at hpos
  obtain ⟨i,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hz : V.ν (z^i) = 0 := by simpa using V.pow (V.of_pow_one hn h.pow_eq_one) i
  have hp := lt_of_le_of_ne (V.ν.map_le_sub hu.ge hz.ge) ne.symm
  have e : (z^i*y)^n=y^n := by rw [mul_pow,pow_right_comm,h.pow_eq_one,one_pow,one_mul]
  refine ⟨z^i*y,e,?_⟩
  have a : 0<V.ν (x/(z^i*y)-1) := by rw [mul_comm,← div_div, V.ratio_depth hz];exact hp
  rw [← V.simple a unit,div_pow,e,V.ratio_depth yp,hx]

/-- Distances to all the other roots once a nearest one is chosen.
The case of tied maxima requires only the ultrametric inequality. -/
theorem other_root (h : V.ν (x-y) = s) (d0 : V.ν (y-z)=d)
    (great : V.ν (x-z) ≤ V.ν (x-y)) : V.ν (x-z)=((min s d:ℚ):WithTop ℚ) := by
  by_cases le : s ≤ d
  · rw [min_eq_left le,← h]
    apply le_antisymm great
    have a := V.ν.map_le_add (le_refl (V.ν (x-y)))
        (show V.ν (x-y) ≤ V.ν (y-z) by rwa [h,d0,WithTop.coe_le_coe])
    simpa using a
  rw [min_eq_right (le_of_not_ge le),← d0,show x-z=x-y+(y-z) by ring]
  exact V.ν.map_add_eq_of_lt_right (by rw [h,d0,WithTop.coe_lt_coe];exact lt_of_not_ge le)

def branch (p : ℕ) (t : ℚ) := t+(p-1:ℚ)*min t (1/(p-1:ℚ))

theorem root_distance (h : z^p = 1) (h' : y^p=1) (ne : y ≠ z) :
    V.ν (y-z) = ((1/(p-1:ℚ):ℚ):WithTop ℚ) := by
  have hz := V.of_pow_one V.pos h
  rw [← V.ratio_depth (by simpa using hz)]
  apply V.p_sep
  · rw [div_pow,h,h',div_one]
  · exact mt (div_eq_one_iff_eq (V.nz hz)).mp ne

theorem wild_choice (h : IsPrimitiveRoot z p) (spos : 0<s) (hx : V.ν (x^p-1)=s) :
    ∃ i : ℕ, ∃ t : ℚ, 0<t ∧ V.ν (x-z^i)=t ∧ s=branch p t := by
  have hp := V.pos
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range p) (fun i => V.ν (x-z^i)) (nonempty_range_iff.mpr hp.ne')
  have p0 : (z^i)^p=1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
  have e : x ≠ z^i := by
    intro eq
    rw [eq,p0,sub_self,V.zero] at hx
    exact (WithTop.coe_lt_top s).ne hx.symm
  obtain ⟨t,ht⟩ := V.exists_val (sub_ne_zero.mpr e)
  have rest (k : ℕ) (hk : k ∈ range (p-1)) :
      V.ν (x/z^i-z^(k+1)) = ((min t (1/(p-1:ℚ)):ℚ):WithTop ℚ) := by
    have zeta := V.of_pow_one hp p0
    have zne := V.nz zeta
    have a := h.pow_ne_one_of_pos_of_lt (l:=k+1) (by omega) (by rw [mem_range] at hk;omega)
    have b : (z^i*z^(k+1))^p=1 := by rw [mul_pow,p0,pow_right_comm,h.pow_eq_one,one_pow,one_mul]
    have c : z^i ≠ z^i*z^(k+1) := by
      intro g
      exact a (mul_left_cancel₀ zne (g.symm.trans (mul_one _).symm))
    obtain ⟨j,hj,ej⟩ := h.eq_pow_of_pow_eq_one b
    have w := V.other_root ht (V.root_distance b p0 c) (by rw [← ej];exact hmax j (mem_range.mpr hj))
    rw [← V.near_mul (x:=x/z^i-z^(k+1)) (y:=z^i) (by simpa using zeta),
        sub_mul,div_mul_cancel₀ _ zne,mul_comm (z^(k+1)),w]
  have h0 : V.ν (x/z^i-1) = t := by rw [V.ratio_depth (by simpa using V.of_pow_one hp p0),ht]
  have sum_eq : s=branch p t := by
    have f := V.factor h hp (x/z^i)
    rw [div_pow,p0,div_one,hx,show range p=range (p-1+1) by rw [Nat.sub_add_cancel hp],sum_range_succ',
      sum_congr rfl rest,sum_const,card_range,← WithTop.coe_nsmul,nsmul_eq_mul,pow_zero,h0,
      ← WithTop.coe_add,WithTop.coe_inj,Nat.cast_sub hp,Nat.cast_one] at f
    rw [branch,add_comm];exact f
  refine ⟨i,t,?_,ht,sum_eq⟩
  by_contra! a
  have u : 0 ≤ (p-1:ℚ) := sub_nonneg.mpr (by exact_mod_cast hp)
  have w := mul_nonpos_of_nonneg_of_nonpos u ((min_le_left t (1/(p-1:ℚ))).trans a)
  unfold branch at sum_eq
  linarith

end ABC3.Twelve.PrimeVal

namespace ABC3.Twelve.PrimeVal
open Finset
variable {E : Type} [Field E] {p n : ℕ} (V : PrimeVal E p)
  {x y z : E} {s t d : ℚ}


def cut (p : ℕ) : ℚ := 1/(p-1:ℚ)

theorem cut_pos (hp : p.Prime) : 0 < cut p := by
  exact one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast hp.one_lt))
theorem cut_le (hp : p.Prime) : cut p ≤ 1 := by
  exact one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) (by
    have : 2 ≤ (p:ℚ) := by exact_mod_cast hp.two_le
    linarith) |>.trans (by norm_num)
theorem branch_min (hp : p.Prime) (t : ℚ) : branch p t = min (p*t) (1+t) := by
  have h : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [branch,mul_min_of_nonneg _ _ h.le,mul_one_div_cancel h.ne',← min_add_add_left]
  congr 1 <;> ring

theorem branch_inv (hp : p.Prime) (eq : s=branch p t) : t=max (s/p) (s-1) := by
  have h : (0:ℚ)<p := by exact_mod_cast hp.pos
  rw [branch_min hp] at eq
  rcases min_choice ((p:ℚ)*t) (1+t) with a|a
  · have r := min_le_right ((p:ℚ)*t) (1+t)
    rw [a] at r eq
    rw [max_eq_left (by rw [eq,mul_div_cancel_left₀ _ h.ne'];linarith),eq,mul_div_cancel_left₀ _ h.ne']
  have r := min_le_left ((p:ℚ)*t) (1+t)
  rw [a] at r eq
  rw [max_eq_right ((div_le_iff₀ h).mpr (by rw [eq];linarith)),eq,add_sub_cancel_left]

theorem shallow (hp : p.Prime) (eq : s=branch p t) (h : s ≤ 1+cut p) : t=s/p := by
  rw [branch_inv hp eq,max_eq_left]
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : 0<(p:ℚ))]
  have w := mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le : (1:ℚ) ≤ p))
  rw [add_mul,cut,one_div_mul_cancel (sub_pos.mpr (by exact_mod_cast hp.one_lt)).ne'] at w
  linarith

theorem deep (hp : p.Prime) (eq : s=branch p t) (h : 1+cut p ≤ s) : t=s-1 := by
  rw [branch_inv hp eq,max_eq_right]
  rw [div_le_iff₀ (by exact_mod_cast hp.pos : 0<(p:ℚ))]
  have w := mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le : (1:ℚ) ≤ p))
  rw [add_mul,cut,one_div_mul_cancel (sub_pos.mpr (by exact_mod_cast hp.one_lt)).ne'] at w
  linarith

theorem choose_wild {m : ℕ} (hz : IsPrimitiveRoot z (m*p)) (hm : 0<m)
    (unit : ¬p∣m) (spos : 0<s) (hx : V.ν (x^(m*p)-1)=s) :
    ∃ w : E, w^(m*p)=1 ∧ ∃ t : ℚ, 0<t ∧ V.ν (x/w-1)=t ∧ s=branch p t := by
  have hn := Nat.mul_pos hm V.pos
  have hp := hz.pow hn (rfl : m*p=m*p)
  have hr := hz.pow hn (Nat.mul_comm m p)
  rw [pow_mul] at hx
  obtain ⟨i,t,ht,et,spec⟩ := V.wild_choice hp spos hx
  rw [pow_right_comm z] at et
  have vz : V.ν (z^i)=0 := by simpa using V.pow (V.of_pow_one hn hz.pow_eq_one) i
  obtain ⟨w,e,v⟩ := V.choose_simple hr hm unit vz ht et
  refine ⟨w,?_,t,ht,v,spec⟩
  rw [pow_mul,e,← pow_mul,pow_right_comm,hz.pow_eq_one,one_pow]

theorem choose_tame (hz : IsPrimitiveRoot z n) (hn : 0<n)
    (unit : ¬p∣n) (spos : 0<s) (hx : V.ν (x^n-1)=s) :
    ∃ w : E, w^n=1 ∧ V.ν (x/w-1)=s := by
  simpa only [one_pow] using V.choose_simple hz hn unit V.one spos
    (x:=x) (by rwa [one_pow])

end ABC3.Twelve.PrimeVal

/-! Algebraic coefficients in a single slot of the spectral comparison.
The exact ring map is the compatible family of algebraic lifts to all
truncations of this slot. -/
namespace ABC3.Twelve
open Period Period.Slot
noncomputable section
variable {E R K : Type} [Field E] [CommRing R] [Field K] {p : ℕ}

structure Lift (V : PrimeVal E p) (P : Slot R K) where
  ι : E →+* R
  val : ∀ x, P.ord (ι x) = V.ν x
  full : P.Full

namespace Lift
variable {V : PrimeVal E p} {P : Slot R K} (L : Lift V P)
variable {x y z : E} {t s a b c d : ℚ}

def J (x : E) := P.Jet (L.ι x) 0 0 0
def D (x : E) (s b c : ℚ) := P.Decay (L.ι x) s b c
def Coeff (F : Subfield E) :=
  ∀ x ∈ F, V.At 0 x → L.ι x ∈ P.S

theorem at_iff : P.At s (L.ι x) ↔ V.At s x := by
  unfold Slot.At PrimeVal.At;rw [L.val]

include L in
theorem natural (n : ℕ) : P.ord (n:R) = V.ν (n:E) := by rw [← L.val,map_natCast]
theorem one : L.J 1 := by rw [J,map_one];exact Jet.one _
theorem nat (n : ℕ) : L.J n := by rw [J,map_natCast];exact Jet.nat _ _
theorem integer (n : ℤ) : L.J n := by
  rw [J,map_intCast]
  exact (P.fil_zero.mpr (intCast_mem P.S n)).jet _ _

variable {L}

theorem J.add (f : L.J x) (g : L.J y) : L.J (x+y) := by rw [J,map_add];exact Jet.add f g
theorem J.sub (f : L.J x) (g : L.J y) : L.J (x-y) := by rw [J,map_sub];exact Jet.sub f g
theorem J.neg (f : L.J x) : L.J (-x) := by rw [J,map_neg];exact Jet.neg f
theorem J.mul (f : L.J x) (g : L.J y) : L.J (x*y) := by rw [J,map_mul];exact Jet.mul0 f g
theorem J.pow (f : L.J x) (n : ℕ) : L.J (x^n) := by rw [J,map_pow];exact Jet.pow0 f n
theorem J.inv (f : L.J x) (h : V.ν x = 0) : L.J x⁻¹ := by
  exact Jet.inv0 L.full f ((L.val _).trans h)
    (by rw [← map_mul,mul_inv_cancel₀ (V.nz (V.unit h)),map_one])
theorem J.div (f : L.J x) (g : L.J y) (h : V.ν y = 0) : L.J (x/y) := by
  rw [div_eq_mul_inv];exact f.mul (g.inv h)
theorem J.val (f : L.J x) : V.At 0 x := L.at_iff.mp (Jet.constant f)
theorem J.depth (f : L.J x) (h : V.At s x) (hs : 0 ≤ s) : L.D x s s (2*s) :=
  (Jet.split L.full f (L.at_iff.mpr h) hs).weaken le_rfl (by linarith) (by linarith)
theorem J.decay (f : L.J x) (hb : 0 ≤ b) (hc : 0 ≤ c) : L.D x 0 b c :=
  Jet.weaken f le_rfl (by linarith) (by linarith)
theorem J.regular {n : ℕ} (f : L.J (x^n)) (h : V.ν (n:E) = 0) (u : V.ν x=0) (h2 : 2 ≤ n) :
    L.J x := by
  rw [J,map_pow] at f
  exact regular_root L.full h2 ((L.natural n).trans h) ((L.val _).trans u) f

theorem D.jet (f : L.D x s b c) : P.Jet (L.ι x) s (s-b) (s-c) := f
theorem D.val (f : L.D x s b c) : V.At s x := L.at_iff.mp f.jet.constant
theorem D.weaken (f : L.D x s b c) (h0 : t ≤ s) (h1 : t-a ≤ s-b)
    (h2 : t-d ≤ s-c) : L.D x t a d := Decay.weaken f h0 h1 h2
theorem D.add (f : L.D x s b c) (g : L.D y s b c) :
    L.D (x+y) s b c := by rw [D,map_add]; exact Decay.add f g
theorem D.neg (f : L.D x s b c) : L.D (-x) s b c := by rw [D,map_neg];exact Decay.neg f
theorem D.sub (f : L.D x s b c) (g : L.D y s b c) :
    L.D (x-y) s b c := by rw [D,map_sub];exact Decay.sub f g
theorem D.mul (f : L.D x s b c) (g : L.D y t b c) (bc : 2*b ≤ c) :
    L.D (x*y) (s+t) b c := by rw [D,map_mul];exact Decay.mul f g bc
theorem D.mul_unit (f : L.D x s b c) (g : L.J y) (hb : 0 ≤ b) (hc : b ≤ c) :
    L.D (x*y) s b c := by rw [D,map_mul];exact Decay.mul_unit f g hb hc
theorem D.pow (f : L.D x s b c) (k : ℕ) (bc : 2*b ≤ c) :
    L.D (x^k) (k*s) b c := by rw [D,map_pow];exact Decay.pow f k bc
theorem D.div (g : L.D z t b c) (f : L.D x s b c) (ex : V.ν x = s)
    (hb : 0 ≤ b) (hc : 2*b ≤ c) : L.D (z/x) (t-s) b c :=
  Decay.divide L.full f g ((L.val _).trans ex) (by rw [← map_mul,mul_div_cancel₀ _ (V.nz ex)]) hb hc
theorem D.inv (f : L.D x s b c) (ex : V.ν x = s)
    (hb : 0 ≤ b) (hc : 2*b ≤ c) : L.D x⁻¹ (-s) b c :=
  Decay.inv L.full f ((L.val _).trans ex) (by rw [← map_mul,mul_inv_cancel₀ (V.nz ex),map_one]) hb hc
theorem D.integral (f : L.D x s b c) (hs : 0 ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    L.J x := f.jet.weaken hs (by linarith) (by linarith)

theorem Coeff.jet {F : Subfield E} (h : L.Coeff F) (hx : x ∈ F) (v : V.At 0 x) :
    L.J x := (P.fil_zero.mpr (h x hx v)).jet _ _

/-- Expansion in powers of one element of minimal positive valuation.
The residual unit only has to have integral coefficients. -/
theorem uniform_power {π : E} {k : ℕ} (hp : L.J π) (hv : V.ν π = d)
    (hd : 0 ≤ d) (hu : L.J (x/π^k)) :
    L.D x (k*d) d (2*d) := by
  have h := ((hp.depth hv.ge hd).pow k le_rfl).mul_unit hu hd (by linarith)
  rwa [mul_div_cancel₀ x (pow_ne_zero k (V.nz hv))] at h

end Lift
end
end ABC3.Twelve

namespace ABC3.Twelve.Lift
open Period Period.Slot PrimeVal
variable {E R K : Type} [Field E] [CommRing R] [Field K] {p n : ℕ}
  {V : PrimeVal E p} {P : Slot R K} {L : Lift V P}
  {x y z : E} {t s a b c d e v : ℚ}


theorem D.simple_root (hn : 2 ≤ n) (h : ¬p∣n) (f : L.D (x^n) (n*s) b c)
    (val : V.ν x = s) (hb : 0 ≤ b) (hc : 2*b ≤ c) : L.D x s b c := by
  have e := (L.natural n).trans (V.of_not_dvd h)
  have hm : P.At (0-0) (↑(n.choose 2):R) := by
    rw [sub_zero];exact integral_at (natCast_mem P.S _)
  rw [D,map_pow] at f
  refine solve_root L.full hn e hm (Jet.nat P _).pair ((L.val x).trans val)
    (u:=-b) (w:=-c) ?_ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simpa only [sub_eq_add_neg] using (show P.Jet _ _ _ _ from f)

theorem D.wild_root (hn : 2 ≤ n) (he : V.ν (n:E)=e) (h₂ : V.ν 2 = v)
    (hd : L.D (n:E) e d (2*d)) (f : L.D (x^n) (n*s) d (2*d))
    (val : V.ν x = s) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hv : 0 ≤ v) :
    L.D x s (d+e) (2*(d+e)+v) := by
  have h := (L.natural n).trans he
  have m : P.ord 2=v := by simpa using (L.natural 2).trans (by simpa using h₂)
  rw [D,map_pow] at f
  rw [D,map_natCast] at hd
  refine solve_root L.full hn h (at_choose h m) (Jet.pair hd) ((L.val x).trans val)
    (u:=-d) (w:=-(2*d)) ?_ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simpa only [sub_eq_add_neg] using (show P.Jet _ _ _ _ from f)

theorem D.close (h : ¬p∣n) (f : L.D (x^n-1) t b c)
    (value : V.ν (x-1)=t) (ht : 0<t) (hb : 0 ≤ b) (hc : 2*b ≤ c) :
    L.D (x-1) t b c := by
  have unit := V.unit_of_near (by rw [value];exact_mod_cast ht) V.one
  rw [D,map_sub,map_one,map_pow] at f
  rw [D,map_sub,map_one]
  have a := (L.at_iff.mpr (show V.At t (x-1) from value.ge))
  rw [map_sub,map_one] at a
  exact Decay.near_root L.full ((L.natural n).trans (V.abs_unit h)) ((L.val x).trans unit) a ht.le f hb hc

theorem D.near_wild (hp : p=2 ∨ p=3 ∨ p=5) (h₂ : V.ν 2 = v)
    (hd : L.D (p:E) 1 d (2*d)) (f : L.D (x^p-1) s d (2*d))
    (value : V.ν (x-1)=t) (ht : 0<t)
    (h1 : s ≤ 1+t) (h2 : s ≤ p*t) (hd0 : 0 ≤ d) (h3 : 1+b ≤ s-d) (h4 : 1+c ≤ s-2*d)
    (h5 : c ≤ b-d) (h6 : c ≤ 2*b-v) : P.Jet (L.ι (x-1)) t b c := by
  have unit := V.unit_of_near (by rw [value];exact_mod_cast ht) V.one
  rw [D,map_sub,map_one,map_pow] at f
  rw [D,map_natCast] at hd
  have m : P.ord 2=v := by simpa using (L.natural 2).trans (by simpa using h₂)
  have a := L.at_iff.mpr (show V.At t (x-1) from value.ge)
  rw [map_sub,map_one] at a ⊢
  exact wild_near L.full hp ((L.natural p).trans V.norm) m hd
    ((L.val x).trans unit) a ht.le f h1 h2 hd0 h3 h4 h5 h6

theorem D.deep_wild (hp : p=2 ∨ p=3 ∨ p=5) (h₂ : V.ν 2 = v)
    (hd : L.D (p:E) 1 d (2*d)) (f : L.D (x^p-1) (1+t) d (2*d))
    (value : V.ν (x-1)=t) (ht : 0<t) (h2 : 1+t ≤ p*t) (hd0 : 0 ≤ d) (hv : v ≤ t) :
    L.D (x-1) t d (2*d) :=
  D.near_wild hp h₂ hd f value ht le_rfl h2 hd0 (by linarith) (by linarith) (by linarith) (by linarith)

theorem D.shallow_wild (hp : p=2 ∨ p=3 ∨ p=5) (h₂ : V.ν 2 = v)
    (hd : L.D (p:E) 1 d (2*d)) (f : L.D (x^p-1) s d (2*d))
    (value : V.ν (x-1)=t) (ht : 0<t) (hs : s ≤ 1) (h2 : s ≤ p*t)
    (hd0 : 0 ≤ d) (hv : 0 ≤ v) :
    L.D x 0 (1+d-s) (2*(1+d-s)+v) := by
  have q : L.D (x-1) 0 (1+d-s) (2*(1+d-s)+v) :=
    (D.near_wild hp h₂ hd f value ht (by linarith) h2 hd0 (b:=s-1-d) (c:=2*(s-1-d)-v)
      (by linarith) (by linarith) (by linarith) (by linarith)).weaken ht.le (by linarith) (by linarith)
  simpa only [sub_add_cancel] using q.add (L.one.decay (by linarith) (by linarith))

end ABC3.Twelve.Lift

namespace ABC3.Twelve.Lift
open Period Period.Slot PrimeVal
variable {E R K : Type} [Field E] [CommRing R] [Field K] {p n : ℕ}
  {V : PrimeVal E p} {P : Slot R K} {L : Lift V P}
  {x y z : E} {t s a b c d e v : ℚ}


theorem quadratic (hx : V.At 0 x) (hy : L.J y) (hz : L.J (x^2+y*x))
    (hv : V.ν (2*x+y) = 0) : L.J x := by
  obtain ⟨u,hu,ev⟩ := (L.at_iff.mpr hx).lift
  have g := hu.jet 0 0
  have der := ((Jet.nat P 2).mul0 g).add (show P.Jet _ _ _ _ from hy)
  have dv : P.ord ((2:R)*u+L.ι y)=((0:ℚ):WithTop ℚ) := by
    have m := (L.val _).trans hv
    rw [map_add,map_mul,map_ofNat] at m
    unfold Slot.ord at m ⊢
    rw [map_add,map_mul,ev,← map_mul,← map_add,m,WithTop.coe_zero]
  have j : P.Jet ((2*u+L.ι y)*(L.ι x-u)+(L.ι x-u)^2*1) 0 0 0 := by
    rw [show (2*u+L.ι y)*(L.ι x-u)+(L.ι x-u)^2*1 =
      L.ι (x^2+y*x)-(u^2+L.ι y*u) by rw [map_add,map_pow,map_mul];ring]
    exact Jet.sub hz ((g.pow0 2).add (Jet.mul0 hy g))
  rw [Nat.cast_ofNat] at der
  exact implicit_jet L.full hu ev.symm der.pair dv (P.fil_zero.mpr P.S.one_mem).atLeast
    (by simpa using j) le_rfl (by norm_num) (by norm_num)

theorem shifted_square (hx : V.At 0 x) (hy : L.J y) (hz : L.J z)
    (eq : x^2+y*x=z) (hv : V.ν (2*x+y) = 0) : L.J x :=
  quadratic hx hy (eq.symm ▸ hz) hv

theorem det_order (V : PrimeVal E p) (h : IsPrimitiveRoot z 12) : V.ν (det z) = 0 := by
  have vz := V.of_pow_one (by decide) h.pow_eq_one
  have hz : V.At 0 z := vz.ge
  have hi : V.At 0 z⁻¹ := by simpa [PrimeVal.At] using (V.inv vz).ge
  have a : V.At 0 (partner z) := hz.right (by simpa using hz.pow 2)
  have q : 0 ≤ V.ν (det z) := by simpa [PrimeVal.At,det] using hi.sub hz
  have w : 0 ≤ V.ν (partner z) := by simpa [PrimeVal.At] using a
  have e := V.ν.map_mul (det z) (partner z)
  rw [det_partner h,V.one] at e
  exact le_antisymm (le_trans (le_add_of_nonneg_right w) e.ge) q

theorem zeta_jet (h : IsPrimitiveRoot z 12) (htr : L.J (traceCoord z)) : L.J z := by
  have hz : V.At 0 z := (V.of_pow_one (by decide) h.pow_eq_one).ge
  have hv := det_order V h
  refine shifted_square hz htr.neg L.one.neg ?_ ?_
  · unfold traceCoord
    have : z ≠ 0 := h.ne_zero (by decide)
    field_simp;ring
  · rw [show 2*z + -traceCoord z = -det z by unfold traceCoord det;ring,V.neg,hv]

end ABC3.Twelve.Lift

