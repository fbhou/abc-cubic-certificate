import ABC3.TwelveCyclicTwo
namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}

theorem cyclic_shift [CharZero E] (hz : IsPrimitiveRoot z 12)
    (hm : 0<m) (v : V.ν (x^12-1)=((m:ℚ):WithTop ℚ)) (mem : x^12∈F) :
    ∃ w : E, w^12=1 ∧ (Region.cyclic p m).holds V F x w := by
  have ht : (0:ℚ)<m := by exact_mod_cast hm
  have j : CoeffBound V F (x^12-1) m (step p) (2*step p) :=
    fun _ B => B.int (F.sub_mem mem F.one_mem) v
  rw [Region.cyclic]
  split
  next h =>
    rw [(large_step h).1,mul_one] at j
    refine ordinary_shift hz h ht v j _ ?_
    intro _ R K _ _ P L B
    exact B.coeff.jet mem (V.unit (close_value v ht)).ge
  next h =>
    rcases small_or_large V.prime with rfl|rfl|hp
    · simpa only [Region.cyclic,ite_eq_right h] using cyclic_two hz hm v mem
    · rw [ite_eq_right (by decide : ¬(3:ℕ)=2)]
      split
      next u =>
        subst m
        simpa [step,ram] using wild_flat (a:=0) hz rfl ht (by norm_num) v j
      next u =>
        have r : 1+step 3≤(m:ℚ) := by
          have f : (2:ℚ)≤m := by exact_mod_cast (by omega : 2≤m)
          norm_num [step,ram];linarith
        simpa [step,ram] using wild_shift hz rfl r v j false (by simp)
    · contradiction

theorem pole_estimate (hn : n=12 ∨ (n=6 ∧ p ≠ 2))
    (v : V.ν (x^n)=((m:ℚ):WithTop ℚ))
    (j : CoeffBound V F (x^n) m (step p) (2*step p))
    (prec : p=2 → CoeffBound V F (x^n) m 0 1) :
    (Region.atPole p m n).holds V F x w := by
  have h : 2≤n := by omega
  have u := V.root (by omega) v
  have a : (n:ℚ)*(m/n)=m := by rw [mul_div_cancel₀ _ (by exact_mod_cast (by omega : n≠0))]
  rw [Region.atPole]
  split
  next hp =>
    have b : ¬p∣12 := (large_step hp).2.1 ▸ (conductor_spec V.prime).2.2
    have d : ¬p∣n := fun k => b (k.trans (by rcases hn with rfl|⟨rfl,_⟩ <;> decide))
    rw [(large_step hp).1,mul_one] at j
    refine ⟨u,?_⟩
    intro R K _ _ P L B
    apply Lift.D.simple_root h d _ u (by norm_num) (by norm_num)
    rw [a];exact j L B
  next hp =>
    rcases small_or_large V.prime with rfl|rfl|l
    · have e : n=12 := by omega
      subst n
      rw [ite_eq_left rfl]
      refine ⟨u,?_⟩
      intro R K _ _ P L B
      have vn : V.ν ((12:ℕ):E)=((↑(2:ℕ):ℚ):WithTop ℚ) := by
        rw [show 12=(2:ℕ)^2*3 by rfl,Nat.cast_mul,Nat.cast_pow,
          V.mul (V.pow V.norm 2) (V.of_not_dvd (n:=3) (by decide)),mul_one,add_zero]
      have b := B.wild h vn u (by rw [a];exact prec rfl L B) (by decide)
      norm_num at b;exact b
    · rw [ite_eq_right (by decide : ¬(3:ℕ)=2)]
      refine ⟨u,?_⟩
      intro R K _ _ P L B
      have vn : V.ν ((n:ℕ):E)=((1:ℚ):WithTop ℚ) := by
        rcases hn with rfl|⟨rfl,_⟩
        · rw [show 12=(4:ℕ)*3 by rfl,Nat.cast_mul,V.mul (V.of_not_dvd (n:=4) (by decide)) V.norm,zero_add]
        · rw [show 6=(2:ℕ)*3 by rfl,Nat.cast_mul,V.mul (V.of_not_dvd (n:=2) (by decide)) V.norm,zero_add]
      have b := Lift.D.wild_root h vn (two_order V)
        (B.int (natCast_mem F n) (k:=1) (by simpa using vn)) (by rw [a];exact j L B)
          u (ram_spec V.prime).2.2.1.le (by norm_num) (by norm_num)
      norm_num [step,ram] at b;exact b
    · contradiction

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}

/-- A small square root of either ratio in a measured dihedral leg. -/
def cayley (y : E) := (1+y)/(1-y)

theorem nonzero_one (v : V.ν y=t) (ht : 0<t) :
    V.ν (1-y)=0 := by rw [V.ν.map_sub_eq_of_lt_left (by rw [V.one,v];exact_mod_cast ht),V.one]

theorem cayley_first (h : 1-y≠0) :
    cayley y-1=2*y/(1-y) := by rw [cayley,div_sub_one h];ring

theorem cayley_second (h : 1-y≠0) :
    (cayley y)^2-1=4*y/(1-y)^2 := by rw [cayley,div_pow,div_sub_one (pow_ne_zero 2 h)];ring

theorem cayley_depth (u : V.ν (2:E)=a) (v : V.ν y=t) (ht : 0<t) :
    V.ν ((cayley y)^2-1) = ((t+2*a:ℚ):WithTop ℚ) := by
  have w := V.unit (nonzero_one v ht)
  have q : V.ν (4:E) = ((2*a:ℚ):WithTop ℚ) := by
    have f := V.pow u 2
    rw [show (2:E)^2=4 by ring,Nat.cast_ofNat] at f;exact f
  rw [cayley_second (V.nz w),V.div (V.mul q v) (V.pow w 2),mul_zero,sub_zero,add_comm]

theorem cayley_bound (v : V.ν y=t) (ht : 0<t)
    (j : CoeffBound V F y t (step p) (2*step p)) :
    CoeffBound V F ((cayley y)^2-1) t (step p) (2*step p) := by
  have w := V.unit (nonzero_one v ht)
  rw [cayley_second (V.nz w)]
  intro R K _ _ P L B
  have hd := (ram_spec V.prime).2.2.1.le
  have f := j L B
  have g := (L.one.decay hd (show 0 ≤ 2*step p by linarith)).sub
    (f.weaken ht.le (by linarith) (by linarith))
  have q : L.J (4:E) := by simpa using L.nat 4
  have r : L.D (4*y) t (step p) (2*step p) := by rw [mul_comm];exact f.mul_unit q hd (by linarith)
  simpa only [mul_zero,sub_zero] using r.div (g.pow 2 le_rfl) (V.pow w 2) hd le_rfl

theorem cayley_integral (v : V.ν y=((1:ℚ):WithTop ℚ)) (hp : ¬p∣2)
    (h : y^2∈F) : IntegralBound V F (cayley y ^ 2) := by
  intro R K _ _ P L B
  have r : V.ν (y/p)=0 := by rw [V.div v V.norm,sub_self,WithTop.coe_zero]
  have e := B.unit_root (x:=y/p) (by rw [div_pow];exact F.div_mem h (F.pow_mem (natCast_mem F _) _)) hp r
  have q := e.mul (L.nat p)
  rw [div_mul_cancel₀ _ (V.nz V.norm)] at q
  exact ((L.one.add q).div (L.one.sub q) (nonzero_one v (by norm_num))).pow 2

theorem both_odd (hz : IsPrimitiveRoot z 12) (hp : p≠2)
    (hm : 0<m) (val : V.ν y=((m/2:ℚ):WithTop ℚ)) (mem : y^2 ∈ F)
    (eq : x^12=(cayley y)^2) : ∃ w : E, w^12=1 ∧ (Region.both p m).holds V F x w := by
  have ht : 0 < (m/2:ℚ) := by positivity
  have p2 : ¬p∣2 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    have := V.prime.two_le
    omega
  have v : V.ν (x^12-1)=((m/2:ℚ):WithTop ℚ) := by
    rw [eq,cayley_depth (V.unit (by simpa using V.abs_unit p2)) val ht];simp
  have c : CoeffBound V F y (m/2) (step p) (2*step p) := by
    intro R K _ _ P L B
    by_cases h : 5≤p
    · exact B.root (by decide : 2≤2) mem p2 val (k:=m) (by norm_num)
    · have hs : p=3 := by rcases small_or_large V.prime with d|d|d <;> tauto
      exact B.half_root mem hs val
  have j : CoeffBound V F (x^12-1) (m/2) (step p) (2*step p) := by
    rw [eq];exact cayley_bound val ht c
  rw [Region.both]
  split
  next h =>
    rw [(large_step h).1,mul_one] at j
    refine ordinary_shift hz h ht v j _ ?_
    intro clip
    rw [decide_eq_true_eq] at clip
    subst m
    rw [eq]; exact cayley_integral (by simpa using val) p2 mem
  next h =>
    have hs : p=3 := by rcases small_or_large V.prime with d|d|d <;> tauto
    split
    next m2 =>
      have h' : (m:ℚ)/2 ≤ 1 := by
        have : (m:ℚ) ≤ 2 := by exact_mod_cast m2
        linarith
      simpa only [ite_eq_right hp,add_zero] using wild_flat (a:=0) hz hs ht h' v j
    next m2 =>
      have h' : 1+step p ≤ (m:ℚ)/2 := by
        have : (3:ℚ) ≤ m := by exact_mod_cast (by omega : 3≤m)
        subst p;norm_num [step,ram];linarith
      exact wild_shift hz hs h' v j false (by simp)

end ABC3.Twelve

