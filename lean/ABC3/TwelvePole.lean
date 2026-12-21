import ABC3.TwelveUnit

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem value_sum (hx : V.ν x=s) (hy : V.ν y=t)
    (sum : V.ν (x+y)=d) (mul : V.ν (x*y)=v) :
    s+t=v ∧ min s t ≤ d ∧ (s≠t → min s t=d) := by
  have e := V.ν.map_add x y
  have f := V.mul hx hy
  rw [hx,hy,sum,← WithTop.coe_min,WithTop.coe_le_coe] at e
  rw [mul,WithTop.coe_inj] at f
  refine ⟨f.symm,e,?_⟩
  intro ne
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    exact WithTop.coe_inj.mp (hx.symm.trans ((V.ν.map_add_eq_of_lt_left
      (by rw [hx,hy,WithTop.coe_lt_coe]; exact h)).symm.trans sum))
  · rw [min_eq_right h.le]
    exact WithTop.coe_inj.mp (hy.symm.trans ((V.ν.map_add_eq_of_lt_right
      (by rw [hx,hy,WithTop.coe_lt_coe]; exact h)).symm.trans sum))

theorem pole_pair (val : V.ν (1-y^2)=s) (two : V.ν 2=d) :
    ∃ a b : ℚ, V.ν (1+y)=a ∧ V.ν (1-y)=b ∧
      a+b=s ∧ min a b ≤ d ∧ (a≠b → min a b=d) := by
  have h : V.ν ((1+y)*(1-y))=s := by rwa [show (1+y)*(1-y)=1-y^2 by ring]
  obtain ⟨u,w⟩ := mul_ne_zero_iff.mp (V.nz h)
  obtain ⟨a,ha⟩ := V.exists_val u
  obtain ⟨b,hb⟩ := V.exists_val w
  exact ⟨a,b,ha,hb,value_sum ha hb (by rw [show 1+y+(1-y)=2 by ring];exact two) h⟩

theorem pole_large (val : V.ν (1-y^2)=s) (two : V.ν 2=d) (ge : 2*d ≤ s) :
    V.ν (1+y)=((s-d:ℚ):WithTop ℚ) ∧ V.ν (1-y)=d ∨
    V.ν (1-y)=((s-d:ℚ):WithTop ℚ) ∧ V.ν (1+y)=d := by
  obtain ⟨a,b,ha,hb,eq,mn,h⟩ := pole_pair val two
  have m : min a b=d := by
    by_cases e : a=b
    · rw [e,min_self] at mn ⊢;linarith
    exact h e
  rcases le_total a b with l|l
  · rw [min_eq_left l] at m
    right;rw [hb,ha,m,WithTop.coe_inj];exact ⟨by linarith,rfl⟩
  · rw [min_eq_right l] at m
    left;rw [ha,hb,m,WithTop.coe_inj];exact ⟨by linarith,rfl⟩

theorem pole_small {V : PrimeVal E 2} (val : V.ν (1-y^2)=((1:ℚ):WithTop ℚ)) :
    V.ν (1+y)=((1/2:ℚ):WithTop ℚ) ∧ V.ν (1-y)=((1/2:ℚ):WithTop ℚ) := by
  obtain ⟨a,b,ha,hb,eq,_,h⟩ := pole_pair val (two_val V)
  have e : a=b := by
    by_contra ne
    have k := h ne
    linarith [min_le_left a b,min_le_right a b]
  rw [ha,hb,WithTop.coe_inj,WithTop.coe_inj]
  constructor <;> linarith

theorem integral_ratio {r : E} (rF : r ∈ F) (mem : y^2 ∈ F)
    (v : V.ν y = 0) (hr : V.ν r=d) (ht : V.ν 2=d)
    (hB : V.ν (1-y)=d) (hw : V.ν (1-y^2)=((s+2*d:ℚ):WithTop ℚ)) (hs : 0≤s) :
    IntegralBound V F ((1-y)/r) := by
  have ne := V.nz hr
  have a := V.div hw (V.pow hr 2)
  rw [Nat.cast_ofNat,add_sub_cancel_right] at a
  have b := V.div hB hr
  rw [sub_self] at b
  have c := V.div ht hr
  rw [sub_self] at c
  intro R K _ _ P L T
  have w := T.coeff.jet (F.div_mem (F.sub_mem F.one_mem mem) (F.pow_mem rF 2))
    ((show V.At s ((1-y^2)/r^2) from a.ge).weaken hs)
  have g : (2:E) ∈ F := ofNat_mem F _
  have h := T.coeff.jet (F.div_mem g rF) c.ge
  refine Lift.shifted_square b.ge h.neg w.neg ?_ ?_
  · field_simp;ring
  · rw [show 2*((1-y)/r)+-(2/r)=-(2/r*y) by ring,V.neg,V.ν.map_mul,c,v];simp

theorem ratio_scaled {r : E} (rF : r ∈ F) (mem : y^2 ∈ F)
    (v : V.ν y = 0) (hr : V.ν r=d) (ht : V.ν 2=d)
    (hB : V.ν (1-y)=d) {k : ℕ}
    (hw : V.ν (1-y^2)=((k+2*d:ℚ):WithTop ℚ)) :
    V.ν (cayley y) = ((k:ℚ):WithTop ℚ) ∧ CoeffBound V F (cayley y) k (step p) (2*step p) ∧
    (p=2 → CoeffBound V F (cayley y) k 0 1) := by
  have ne := V.nz hr
  have den := V.nz hB
  have a := V.div hw (V.pow hr 2)
  rw [Nat.cast_ofNat,add_sub_cancel_right] at a
  have b := V.div hB hr
  rw [sub_self] at b
  have h : IntegralBound V F ((1-y)/r) := integral_ratio rF mem v hr ht hB hw (by positivity)
  have u : V.ν (((1-y)/r)^2)=0 := by rw [V.pow b,mul_zero,WithTop.coe_zero]
  have eq : cayley y=((1-y^2)/r^2)/((1-y)/r)^2 := by
    unfold cayley
    have e : 1-y^2=(1+y)*(1-y) := by ring
    rw [e,div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 ne),pow_two]
    field_simp
  rw [eq]
  have hf := F.div_mem (F.sub_mem F.one_mem mem) (F.pow_mem rF 2)
  refine ⟨by rw [V.div a (V.unit u),sub_zero],?_,?_⟩
  · intro R K _ _ P L B
    have d0 := (ram_spec V.prime).2.2.1.le
    rw [div_eq_mul_inv]
    exact (B.int hf a).mul_unit (((h L B).pow 2).inv u) d0 (by linarith)
  · intro hp R K _ _ P L B
    subst p
    rw [div_eq_mul_inv]
    exact (B.precise hf a).mul_unit (((h L B).pow 2).inv u) le_rfl (by norm_num)

theorem wild_six {V : PrimeVal E 2} (v : V.ν x=s) (f : CoeffBound V F (x^6) (6*s) 0 1) :
    CoeffBound V F x s 1 3 := by
  intro R K _ _ P L B
  have vn : V.ν ((6:ℕ):E)=((↑(1:ℕ):ℚ):WithTop ℚ) := by
    rw [show 6=(3:ℕ)*2 by rfl,Nat.cast_mul,V.mul (V.of_not_dvd (n:=3) (by decide)) V.norm,zero_add,Nat.cast_one]
  have d := B.wild (n:=6) (by decide) vn v (by rw [Nat.cast_ofNat];exact f L B) (by decide)
  norm_num at d
  exact d

theorem double_pole_high [CharZero E] (mem : y^2∈F) (v : V.ν y = 0)
    (ht : V.ν 2=d) (hB : V.ν (1-y)=d)
    (hw : V.ν (1-y^2)=((m:ℚ):WithTop ℚ)) (hm : 2*d ≤ m) (eq : x^6=cayley y) :
    (Region.doublePole p m).holds V F x w := by
  rw [Region.doublePole]
  split
  next h =>
    subst p
    have hd : d=1 := WithTop.coe_inj.mp (ht.symm.trans (two_val V))
    subst d
    have m2 : 2≤m := by exact_mod_cast (show (2:ℚ)≤m by linarith)
    have e : ((↑(m-2:ℕ):ℚ)+2*1)=m := by rw [Nat.cast_sub m2];push_cast;ring
    rw [← e] at hw
    obtain ⟨a,b,c⟩ := ratio_scaled (ofNat_mem F 2) mem v ht ht hB hw
    rw [← eq] at a b c
    have u := V.root (by decide) a
    rw [ite_eq_right (by omega : m≠1)]
    rw [Nat.cast_sub m2] at u c
    push_cast at u c
    refine ⟨u,wild_six u ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (6:ℚ)≠0)]
    exact c trivial
  next hp =>
    have hd : d=0 := WithTop.coe_inj.mp (ht.symm.trans (by simpa [hp] using two_order V))
    subst d
    have e := ratio_scaled (k:=m) F.one_mem mem v V.unit_one ht hB (by simpa using hw)
    apply pole_estimate (.inr ⟨rfl,hp⟩)
    · rw [eq];exact e.1
    · rw [eq];exact e.2.1
    · exact fun h => False.elim (hp h)

theorem double_pole_low [CharZero E] {V : PrimeVal E 2} (hz : IsPrimitiveRoot z 12)
    (tr : traceCoord z∈F) (rat : ∃ r : ℚ, y^2=(r:E))
    (mem : y^2∈F) (v : V.ν y=0) (hw : V.ν (1-y^2)=((1:ℚ):WithTop ℚ))
    (eq : x^6=cayley y) :
    ∃ w : E, w^12=1 ∧ (Region.doublePole 2 1).holds V F x w := by
  have h := (pole_small hw).2
  have h4 := V.pow (two_val V) 2
  rw [show (2:E)^2=4 by ring,Nat.cast_ofNat,mul_one] at h4
  have val : V.ν (x^12-1)=((1:ℚ):WithTop ℚ) := by
    rw [show 12=6*2 by rfl,pow_mul,eq,cayley_second (V.nz h),V.div (V.mul h4 (V.unit v)) (V.pow h 2)]
    norm_num
  obtain ⟨w,u,s,t,hs,ht,_,e,a,b⟩ := choose4 hz (by norm_num) val
  rw [branch_min V.prime] at a b
  norm_num at a b
  have et : t=1/4 := by grind
  refine ⟨w,u,?_⟩
  rw [Region.doublePole,ite_eq_left rfl,ite_eq_left rfl]
  have ux := V.unit_of_power (x:=x) (n:=12) (by decide) (by rw [val,← WithTop.coe_zero,WithTop.coe_lt_coe];norm_num)
  have uw := V.of_pow_one (by decide) u
  have vx := V.div (V.unit ux) uw
  rw [sub_self] at vx
  refine ⟨val,e.trans (congrArg _ et),wild_six vx ?_⟩
  rw [mul_zero,div_pow,eq]
  intro R K _ _ P L B
  have m := (L.one.sub (unit_square hz tr rat v mem L B)).depth h.ge (by norm_num)
  have d := B.precise_two.weaken le_rfl (a:=1/2) (d:=1) (by norm_num) (by norm_num)
  rw [show (2:ℚ)*(1/2)=1 by norm_num] at m
  have f := d.div m h (by norm_num) (by norm_num)
  have g : L.D (cayley y) 0 0 1 := by
    rw [show cayley y=2/(1-y)-1 by rw [cayley,div_sub_one (V.nz h)];ring]
    exact (f.weaken (by norm_num) (by norm_num) (by norm_num)).sub (L.one.decay le_rfl (by norm_num))
  have sw : w^6=1 ∨ w^6= -1 := sq_eq_one_iff.mp (by rw [← pow_mul];exact u)
  rcases sw with r|r
  · rw [r,div_one];exact g
  · rw [r,div_neg,div_one];exact g.neg

end ABC3.Twelve
