import ABC3.TwelvePresent

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


def Precision (V : PrimeVal E p) (F : Subfield E) (x : E) :=
  V.At 1 x ∧ IntegralBound V F (x/p)

theorem Precision.bound (h : Precision V F x) :
    CoeffBound V F x 1 (step p) (2*step p) := by
  intro R K _ _ P L B
  have d := (ram_spec V.prime).2.2.1.le
  have g := B.p_jet.mul_unit (h.2 L B) d (by linarith)
  rwa [mul_div_cancel₀ x (V.nz V.norm)] at g

theorem Precision.neg (h : Precision V F x) : Precision V F (-x) := by
  refine ⟨h.1.neg,?_⟩
  intro R K _ _ P L B
  rw [neg_div];exact (h.2 L B).neg

theorem Precision.mul (h : Precision V F x) (u : V.At 0 y) (j : IntegralBound V F y) :
    Precision V F (x*y) := by
  refine ⟨h.1.right u,?_⟩
  intro R K _ _ P L B
  rw [mul_div_right_comm];exact (h.2 L B).mul (j L B)

theorem Precision.div (h : Precision V F x) (u : V.ν y=0) (j : IntegralBound V F y) :
    Precision V F (x/y) := by
  rw [div_eq_mul_inv]
  apply h.mul (by simpa [PrimeVal.At] using (V.inv (V.unit u)).ge)
  intro R K _ _ P L B;exact (j L B).inv u

theorem precision_field (hx : x ∈ F) (h : V.At 1 x) : Precision V F x := by
  refine ⟨h,?_⟩
  intro R K _ _ P L B
  exact B.coeff.jet (F.div_mem hx (natCast_mem F _)) (by simpa using divide_at h V.norm)

theorem precision_int (V : PrimeVal E p) (F : Subfield E) {k : ℤ} (h : (p:ℤ)∣k) :
    Precision V F (k:E) := by
  apply precision_field (intCast_mem F _)
  obtain ⟨r,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_natCast]
  exact (show V.At 1 (p:E) from V.norm.ge).right (by simpa [PrimeVal.At] using V.integer r)

theorem reach_unit (hp : p=3 ∨ p=5) (v : V.ν y=0) (h : V.At 1 (y^p-1)) :
    V.At (1/p) (y-1) := by
  have integral : V.At 0 y := (V.unit v).ge
  have b : V.At 1 (y^p-1-(y-1)^p) := by
    rcases hp with rfl|rfl
    · rw [show y^3-1-(y-1)^3=3*(y^2-y) by ring]
      have q : V.At 1 (3:E) := by simpa [PrimeVal.At] using V.norm.ge
      exact q.right ((show V.At 0 (y^2) by simpa using integral.pow 2).sub integral)
    · rw [show y^5-1-(y-1)^5=5*(y^4-(y^3+y^3)+(y^2+y^2)-y) by ring]
      have q : V.At 1 (5:E) := by simpa [PrimeVal.At] using V.norm.ge
      have r (i : ℕ) : V.At 0 (y^i) := by simpa using integral.pow i
      exact q.right ((((r 4).sub ((r 3).add (r 3))).add ((r 2).add (r 2))).sub integral)
  have d := h.sub b
  rw [sub_sub_cancel] at d
  by_cases ne : y=1
  · rw [ne,sub_self];exact V.at_zero
  obtain ⟨u,hu⟩ := V.exists_val (sub_ne_zero.mpr ne)
  have l := d.le (V.pow hu p)
  unfold PrimeVal.At
  rw [hu,WithTop.coe_le_coe,div_le_iff₀ (by exact_mod_cast V.pos),mul_comm];exact l

theorem small_unit (hp : p=3 ∨ p=5) (v : V.ν y=0) (j : Precision V F (y^p-1)) :
    V.At (1/p) (y-1) ∧ CoeffBound V F y 0 (step p) (2*step p) := by
  have h := reach_unit hp v j.1
  have d := (ram_spec V.prime).2.2.1.le
  refine ⟨h,?_⟩
  intro R K _ _ P L B
  by_cases hy : y=1
  · rw [hy]; exact L.one.decay d (by linarith)
  obtain ⟨u,hu⟩ := V.exists_val (sub_ne_zero.mpr hy)
  have a := h.le hu
  have b : (0:ℚ)<p := by exact_mod_cast V.pos
  have q : V.ν 2=((0:ℚ):WithTop ℚ) := by
    rcases hp with rfl|rfl <;> simpa using two_order V
  have m := Lift.D.shallow_wild (.inr hp) q B.p_jet (j.bound L B) hu
    ((one_div_pos.mpr b).trans_le a) le_rfl (by rw [div_le_iff₀ b,mul_comm] at a;exact a)
    d le_rfl
  simpa using m

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


def UnitAt (V : PrimeVal E p) (F : Subfield E) (x : E) : Prop :=
  ∃ r : ℕ, (Region.absent r).holds V F x 1

theorem ordinary_unit (hp : 5 ≤ p) (v : V.ν x=0) (a : V.ν (x^12-1)=0)
    (h : IntegralBound V F (x^12)) : UnitAt V F x := by
  have hn : ¬p∣12 := (large_step hp).2.1 ▸ (conductor_spec V.prime).2.2
  refine ⟨0,v,a,?_⟩
  rw [ite_eq_left hp]
  intro R K _ _ P L B
  exact (h L B).regular (V.abs_unit hn) v (by decide)

theorem unit_even (v : V.ν x=0) (a : V.ν (x^12-1)=0) {k : ℕ}
    (hp : p=3 ∧ k=1)
    (h : Precision V F ((x^12)^k+1)) : UnitAt V F x := by
  have pp : p=3 ∨ p=5 := .inl hp.1
  have q : conductor p*p=12 := by rw [hp.1];rfl
  have v0 : V.ν (-((x^conductor p)^k))=0 := by simp [V.ν.map_pow,v]
  have b : Precision V F ((-((x^conductor p)^k))^p-1) := by
    rw [show (-((x^conductor p)^k))^p = -(((x^conductor p)^k)^p) by
      rcases pp with rfl|rfl <;> ring, pow_right_comm (x^conductor p),← pow_mul x,q,
      show -(x^12)^k-1= -((x^12)^k+1) by ring]
    exact h.neg
  obtain ⟨h₁,h₂⟩ := small_unit pp v0 b
  have plus : V.At (1/p) ((x^conductor p)^k+1) := by
    have := h₁.neg
    rwa [neg_sub,sub_neg_eq_add,add_comm] at this
  have hq : V.At 0 ((x^conductor p)^k) := (V.unit (by simp [V.ν.map_pow,v])).ge
  have h₃ : V.At (1/p) ((x^conductor p)^(k*2)-1) := by
    rw [pow_mul,show ((x^conductor p)^k)^2-1=((x^conductor p)^k+1)*((x^conductor p)^k-1) by ring]
    exact plus.right (hq.sub V.at_one)
  have hn : ¬p∣conductor p*k := by
    rcases hp with ⟨rfl,rfl⟩;decide
  have hge : 2 ≤ conductor p*k := by
    rcases hp with ⟨rfl,rfl⟩;decide
  refine ⟨k*2,v,a,?_⟩
  rw [ite_eq_right (by omega : ¬p≥5)]
  refine ⟨⟨h₃,fun _ => by rwa [Nat.mul_div_cancel _ (by decide : 0 < 2)],by omega⟩,?_⟩
  intro R K _ _ P L B
  apply Lift.D.simple_root hge hn _ (V.unit v) (ram_spec V.prime).2.2.1.le le_rfl
  simpa only [neg_neg,mul_zero,← pow_mul] using (h₂ L B).neg

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


inductive Alternative (p : ℕ) (a b : ℤ) : Prop
  | ordinary (hp : 5 ≤ p)
  | minus (hp : p=3) (same : (p:ℤ) ∣ a+b)

variable {A B : ℤ}

theorem residue_ne (h : V.ν (A:E)=0) : (A:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro d
  have a := (precision_int V (⊤ : Subfield E) d).1
  have c := a.le (V.unit h)
  norm_num at c

theorem alternative (ha : V.ν (A:E)=0) (hb : V.ν (B:E)=0)
    (hw : V.ν ((B:E)-A)=0) : Alternative p A B := by
  have a := residue_ne ha
  have b := residue_ne hb
  have w : (B:ZMod p)-A≠0 := by
    rw [← Int.cast_sub]
    exact residue_ne (V:=V) (by rw [Int.cast_sub,hw])
  rcases small_or_large V.prime with rfl|rfl|h
  · exact (show ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → y-x ≠ 0 → False by decide +kernel) _ _ a b w |>.elim
  · have c : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → y-x ≠ 0 → x+y=0 := by decide +kernel
    refine .minus rfl ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add]; exact c _ _ a b w
  · exact .ordinary h

theorem Precision.add (h : Precision V F x) (g : Precision V F y) :
    Precision V F (x+y) := by
  refine ⟨h.1.add g.1,?_⟩
  intro R K _ _ P L T
  rw [add_div];exact (h.2 L T).add (g.2 L T)

theorem Precision.commute (h : Precision V F x) (a : V.At 0 y) (j : IntegralBound V F y) :
    Precision V F (y*x) := by rw [mul_comm];exact h.mul a j

theorem Precision.times (h : Precision V F x) (n : ℕ) :
    Precision V F (n*x) := by
  apply h.commute (by simpa [PrimeVal.At] using V.nat n)
  intro R K _ _ P L _
  exact L.nat n

theorem prec_ratio (F : Subfield E) (hb : V.ν (B:E)=0) (h : (p:ℤ)∣A^n+B^n) :
    Precision V F (((A:E)/B)^n+1) := by
  have ne := V.nz (V.unit hb)
  have f := precision_int V F h
  rw [Int.cast_add,Int.cast_pow,Int.cast_pow] at f
  have u : V.ν ((B:E)^n)=0 := by rw [V.ν.map_pow,hb,nsmul_zero]
  rw [div_pow,← div_self (pow_ne_zero n ne),← add_div]
  apply f.div u
  intro R K _ _ P L T
  exact (L.integer B).pow n

theorem unit_fraction (F : Subfield E) (ha : V.ν (A:E)=0) (hb : V.ν (B:E)=0)
    (hw : V.ν ((B:E)-A)=0) (eq : x^12=(A:E)/B) :
    UnitAt V F x := by
  have u : V.ν (x^12)=0 := by rw [eq,V.div (V.unit ha) (V.unit hb),sub_self,WithTop.coe_zero]
  have a : V.ν (x^12-1)=0 := by rw [eq,V.ratio_depth hb,V.volte,hw]
  have v : V.ν x=0 := by simpa using V.root (by decide) (V.unit u)
  cases alternative ha hb hw with
  | ordinary h =>
    apply ordinary_unit h v a
    intro R K _ _ P L T
    rw [eq]; exact (L.integer _).div (L.integer _) hb
  | minus h e =>
    apply unit_even (k:=1) v a (by omega)
    rw [eq];exact prec_ratio F hb (by simpa using e)

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem pair_units (v : V.ν y=0) (eq : V.ν (1-y^2)=0) :
    V.ν (1+y)=0 ∧ V.ν (1-y)=0 := by
  have e := V.ν.map_mul (1+y) (1-y)
  rw [show (1+y)*(1-y)=1-y^2 by ring,eq] at e
  have h := V.ν.map_le_add V.one.ge v.ge
  have g := V.ν.map_le_sub V.one.ge v.ge
  exact ⟨le_antisymm ((le_add_of_nonneg_right g).trans e.ge) h,
    le_antisymm ((le_add_of_nonneg_left h).trans e.ge) g⟩

theorem cayley_unit (v : V.ν y=0) (eq : V.ν (1-y^2)=0) (hp : p≠2) (hw : x^12=(cayley y)^2) :
    V.ν x=0 ∧ V.ν (x^12-1)=0 := by
  obtain ⟨a,b⟩ := pair_units v eq
  have g : V.ν (cayley y)=0 := by rw [cayley,V.div (V.unit a) (V.unit b),sub_self,WithTop.coe_zero]
  have q : V.ν (x^12)=0 := by rw [hw,V.ν.map_pow,g,nsmul_zero]
  have h : V.ν 2=0 := by simpa [hp] using two_order V
  have u : V.ν (4:E)=0 := by rw [show (4:E)=2^2 by ring,V.ν.map_pow,h,nsmul_zero]
  refine ⟨by simpa using V.root (by decide) (V.unit q),?_⟩
  rw [hw,cayley_second (V.nz (V.unit b)),V.div (V.mul (V.unit u) (V.unit v)) (V.pow (V.unit b) 2)]
  simp

theorem cayley_even (v : V.ν (1-y)=0) (h : Precision V F (y^2+1)) (j : IntegralBound V F y) :
    Precision V F (cayley y ^ 2 + 1) := by
  have ne := V.nz (V.unit v)
  have q : Precision V F (2*(y^2+1)) := by simpa using h.times 2
  rw [cayley,div_pow,div_add_one (pow_ne_zero 2 ne),
    show (1+y)^2+(1-y)^2=2*(y^2+1) by ring]
  apply q.div (by rw [V.ν.map_pow,v,nsmul_zero])
  intro R K _ _ P L T
  exact (L.one.sub (j L T)).pow 2

theorem unit_cayley (F : Subfield E) {A B : ℤ}
    (ha : V.ν (A:E)=0) (hb : V.ν (B:E)=0) (hw : V.ν ((B:E)-A)=0)
    (eq : y^2=(A:E)/B) (hx : x^12=(cayley y)^2) : UnitAt V F x := by
  have u : V.ν (y^2)=0 := by rw [eq,V.div (V.unit ha) (V.unit hb),sub_self,WithTop.coe_zero]
  have g : V.ν y=0 := by simpa using V.root (by decide) (V.unit u)
  have b : V.ν (1-y^2)=0 := by rw [eq,V.volte,V.ratio_depth hb,V.volte,hw]
  have h := alternative ha hb hw
  have hp : p≠2 := by cases h <;> omega
  have e := (pair_units g b).2
  have j : IntegralBound V F y := by
    intro R K _ _ P L T
    apply T.unit_root _ _ g
    · rw [eq];exact F.div_mem (intCast_mem F _) (intCast_mem F _)
    · intro a
      have := V.prime.two_le
      have := Nat.le_of_dvd (by decide) a
      omega
  obtain ⟨v,a⟩ := cayley_unit g b hp hx
  cases h with
  | ordinary h =>
    apply ordinary_unit h v a
    intro R K _ _ P L T
    have f := j L T
    rw [hx,cayley]
    exact ((L.one.add f).div (L.one.sub f) e).pow 2
  | minus h d =>
    apply unit_even (k:=1) v a (by omega)
    rw [hx,pow_one]
    apply cayley_even e _ j
    rw [eq]
    simpa using prec_ratio (n:=1) F hb (by simpa using d)

end ABC3.Twelve

namespace ABC3.Twelve.Cover
open PrimeVal NumberField Period
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p n m : ℕ} {V : PrimeVal E p}
  {t : Triple} {τ : Test} (e : Cover E t τ)


theorem unit_fits (V : PrimeVal E p) (a : V.ν (τ.num t:E)=0)
    (b : V.ν (τ.den t:E)=0) (c : V.ν (τ.other t:E)=0) :
    ∃ r, Fits V e.F.toSubfield e.X e.Y (.absent r) := by
  have w : V.ν ((τ.den t:E)-(τ.num t:E))=0 := by rw [difference,c]
  have u : V.ν ((↑(τ.den t):ℤ):E)=0 := by simpa using b
  have d : V.ν (((↑(τ.den t):ℤ):E)-(τ.num t:E))=0 := by simpa using w
  suffices V.ν e.Y=0 ∧ UnitAt V e.F.toSubfield (e.X/e.Y) by
    obtain ⟨g,r,h⟩ := this
    exact ⟨r,.inl ⟨1,one_pow _,V.unit g,h⟩⟩
  by_cases hd : τ.dihedral
  · have vr : V.ν (e.r^2)=0 := by rw [e.r_sq hd,b]
    have vu : V.ν (e.u^2)=0 := by rw [e.u_sq hd,a]
    have h : V.ν e.r=0 := by simpa using V.root (by decide) (V.unit vr)
    have j : V.ν e.u=0 := by simpa using V.root (by decide) (V.unit vu)
    have g : V.ν (e.u/e.r)=0 := by rw [V.div (V.unit j) (V.unit h),sub_self,WithTop.coe_zero]
    have f : V.ν (1-(e.u/e.r)^2)=0 := by
      simpa using ratio_minus (B:=e.u) vr
        (V.unit (by rw [e.r_sq hd,e.u_sq hd,w]))
    have hy : e.Y^6 = (1:E)*(e.r-e.u) := by rw [one_mul,e.minus_r]
    have y : V.ν (e.Y^6)=0 := by rw [y_value h (one_pow 2) hy,(pair_units g f).2]
    refine ⟨by simpa using V.root (by decide) (V.unit y),
      unit_cayley (y:=e.u/e.r) _ a u d ?_ ?_⟩
    · rw [div_pow,e.u_sq hd,e.r_sq hd,Int.cast_natCast]
    · rw [show 12=6*2 by rfl,pow_mul,ratio_eq (V.nz (V.unit h)) (one_pow 2) e.plus_r hy,one_mul]
  · obtain ⟨hx,hy⟩ := e.cyclicEq hd
    have y : V.ν (e.Y^12)=0 := by rw [hy,b]
    refine ⟨by simpa using V.root (by decide) (V.unit y),unit_fraction _ a u d ?_⟩
    rw [div_pow,hx,hy,Int.cast_natCast]

theorem absent_fits (V : PrimeVal E p) (a : t.a.factorization p=0)
    (b : t.b.factorization p=0) (c : t.c.factorization p=0) :
    ∃ r, Fits V e.F.toSubfield e.X e.Y (.absent r) := by
  apply e.unit_fits V
  · rw [V.int_order (τ.num_ne t)];cases τ <;> simp [Test.num,a,b]
  · rw [V.nat_order (τ.den_pos t).ne'];cases τ <;> simp [Test.den,b,c]
  · rw [V.nat_order (τ.other_pos t).ne'];cases τ <;> simp [Test.other,a,b,c]

end
end ABC3.Twelve.Cover

namespace ABC3.Twelve
open NumberField
variable {t : Triple} {p : ℕ} {τ : Test}

theorem mult_pos {x : ℕ} (h : p∈x.primeFactors) : 0<x.factorization p := by
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at h
  exact Nat.pos_of_ne_zero h

theorem mult_zero {x : ℕ} (h : p∉x.primeFactors) : x.factorization p=0 := by
  rwa [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at h

theorem separate {x y : ℕ} (cop : x.Coprime y) (h : p∈x.primeFactors) :
    p∉y.primeFactors := by
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  intro a
  exact hp.ne_one ((cop.coprime_dvd_left d).eq_one_of_dvd (Nat.mem_primeFactors.mp a).2.1)

inductive Demand where
 | extra
 | occurs (l : Leg) (m : ℕ)
 deriving DecidableEq,Repr

def Demand.allows (p : ℕ) (g : Region) : Demand → Prop
 | .extra => ∃ r, g=.absent r
 | .occurs l m => g=l.region p m

def Test.demand (τ : Test) (t : Triple) (p : ℕ) : Demand :=
  if p∈t.a.primeFactors then .occurs τ.left (t.a.factorization p)
  else if p∈t.b.primeFactors then .occurs τ.right (t.b.factorization p)
  else if p∈t.c.primeFactors then .occurs τ.sum (t.c.factorization p)
  else .extra

theorem Test.split_demand (τ : Test) (t : Triple) (p : ℕ) :
    (τ.demand t p = .extra ∧ t.a.factorization p=0 ∧ t.b.factorization p=0 ∧
      t.c.factorization p=0) ∨
    ∃ l m, τ.demand t p = .occurs l m ∧ 0<m ∧ τ.matchesPrime t p l m := by
  unfold demand
  split
  next a => exact .inr ⟨_,_,rfl,mult_pos a,τ.left_match t
    (mult_zero (separate t.cop a)) (mult_zero (separate t.ac a))⟩
  next a =>
    split
    next b => exact .inr ⟨_,_,rfl,mult_pos b,τ.right_match t
      (mult_zero a) (mult_zero (separate t.bc b))⟩
    next b =>
      split
      next c => exact .inr ⟨_,_,rfl,mult_pos c,τ.sum_match t (mult_zero a) (mult_zero b)⟩
      next c => exact .inl ⟨rfl,mult_zero a,mult_zero b,mult_zero c⟩

theorem Cover.placement {E : Type} [Field E] [NumberField E] (e : Cover E t τ)
    (V : PrimeVal E p) :
    ∃ g : Region, (τ.demand t p).allows p g ∧ Fits V e.F.toSubfield e.X e.Y g := by
  rcases τ.split_demand t p with ⟨a,b,c,d⟩|⟨l,m,h,hm,v⟩
  · obtain ⟨r,u⟩ := e.absent_fits V b c d
    exact ⟨_,by rw [a];exact ⟨r,rfl⟩,u⟩
  · exact ⟨_,by rw [h];exact rfl,e.present_fits V hm v⟩

end ABC3.Twelve

