import ABC3.TwelvePole

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


def Region.isPole : Region → Prop
  | pole .. => True
  | _ => False

def Fits (V : PrimeVal E p) (F : Subfield E) (X Y : E) (g : Region) : Prop :=
  (∃ w, SectionAt V F X Y g w) ∨ (g.isPole ∧ SectionAt V F Y X g 1)

theorem cyclic_section [CharZero E] (hz : IsPrimitiveRoot z 12) (hm : 0<m)
    (mem : x^12 ∈ F) (men : y^12 ∈ F) (vy : V.ν (y^12)=0)
    (v : V.ν (y^12-x^12)=((m:ℚ):WithTop ℚ)) :
    Fits V F x y (.cyclic p m) := by
  have e : V.ν ((x/y)^12-1) = ((m:ℚ):WithTop ℚ) := by
    rw [div_pow,V.ratio_depth vy,V.volte,v]
  obtain ⟨w,u,h⟩ := cyclic_shift hz hm e (show (x/y)^12∈F from
    (div_pow x y 12).symm ▸ F.div_mem mem men)
  have a : V.ν y=0 := by simpa using V.root (by decide) (V.unit vy)
  left
  refine ⟨w,u,?_,h⟩
  unfold Region.cyclic;split_ifs <;> simp [Region.content,a]

theorem pole_section (mem : x^12 ∈ F) (men : y^12 ∈ F) (vy : V.ν (y^12)=0)
    (v : V.ν (x^12)=((m:ℚ):WithTop ℚ)) :
    SectionAt V F x y (.atPole p m 12) 1 := by
  have e : V.ν ((x/y)^12) = ((m:ℚ):WithTop ℚ) := by
    rw [div_pow,V.div v (V.unit vy),sub_zero]
  have a : V.ν y=0 := by simpa using V.root (by decide) (V.unit vy)
  refine ⟨one_pow _,?_,pole_estimate (.inl rfl) e ?_ ?_⟩
  · unfold Region.atPole;split_ifs <;> simp [Region.content,a]
  · intro R K _ _ P L B
    exact B.int (by rw [div_pow];exact F.div_mem mem men) e

  · intro hp R K _ _ P L B
    subst p
    exact B.precise (by rw [div_pow];exact F.div_mem mem men) e

theorem atPole_ispole (p m n : ℕ) : (Region.atPole p m n).isPole := by
  unfold Region.atPole; split_ifs <;> trivial

variable {X Y A B ε : E}
theorem ratio_eq (ha : A≠0) (he : ε^2=1)
    (xx : X^6=A+B) (yy : Y^6=ε*(A-B)) :
    (X/Y)^6=ε*cayley (B/A) := by
  have g : ε⁻¹=ε := inv_eq_of_mul_eq_one_right (by rw [← pow_two,he])
  rw [div_pow,xx,yy,cayley,show 1+B/A=(A+B)/A by rw [add_div,div_self ha],
    show 1-B/A=(A-B)/A by rw [sub_div,div_self ha],div_div_div_cancel_right₀ ha,
    div_eq_mul_inv, mul_inv, g]
  ring

theorem y_value (ha : V.ν A=0) (he : ε^2=1) (yy : Y^6=ε*(A-B)) :
    V.ν (Y^6)=V.ν (1-B/A) := by
  have e : V.ν ε=0 := by simpa using V.of_pow_one (by decide) he
  rw [yy,V.ν.map_mul,e,zero_add,show 1-B/A=(A-B)/A by rw [sub_div,div_self (V.nz (V.unit ha))],
    div_eq_mul_inv,V.near_mul (by simpa using V.inv (V.unit ha))]

theorem two_section (hz : IsPrimitiveRoot z 12) (hm : 0<m) (he : ε^2=1)
    (ma : A^2∈F) (mb : B^2∈F) (ha : V.ν (A^2)=0) (hb : V.ν (B^2)=((m:ℚ):WithTop ℚ))
    (xx : X^6=A+B) (yy : Y^6=ε*(A-B)) :
    Fits V F X Y (.both p m) := by
  have u : V.ν A=0 := by simpa using V.root (by decide) (V.unit ha)
  have v : V.ν (B/A)=((m/2:ℚ):WithTop ℚ) := by
    rw [V.div (V.root (by decide) hb) (V.unit u),sub_zero,Nat.cast_ofNat]
  have vy : V.ν (Y^6)=0 := by rw [y_value u he yy];exact nonzero_one v (by positivity)
  have a : V.ν Y=0 := by simpa using V.root (by decide) (V.unit vy)
  obtain ⟨w,q,h⟩ := dihedral_shift hz he hm v
    (show (B/A)^2∈F by rw [div_pow];exact F.div_mem mb ma) (ratio_eq (V.nz (V.unit u)) he xx yy)
  left
  refine ⟨w,q,?_,h⟩
  unfold Region.both;split_ifs <;> simp [Region.content,a]

theorem double_high [CharZero E] (mem : (B/A)^2∈F) (ha : V.ν A=0) (v : V.ν (B/A)=0)
    (ht : V.ν 2=d) (hB : V.ν (1-B/A)=d)
    (hw : V.ν (1-(B/A)^2)=((m:ℚ):WithTop ℚ)) (hm : 2*d ≤ m)
    (xx : X^6=A+B) (yy : Y^6=A-B) :
    (Region.doublePole p m).isPole ∧ SectionAt V F X Y (.doublePole p m) 1 := by
  have hv : V.ν (Y^6)=d := by
    rw [y_value ha (one_pow 2) (by rw [one_mul];exact yy),hB]
  have q := V.root (by decide) hv
  have eq : (X/Y)^6=cayley (B/A) := by
    simpa only [one_mul] using ratio_eq (V.nz (V.unit ha)) (one_pow 2) xx
      (show Y^6=1*(A-B) by rw [one_mul,yy])
  refine ⟨?_,one_pow _,?_,double_pole_high mem v ht hB hw hm eq⟩
  all_goals
    by_cases h : p=2
    · subst p
      have hd : d=1 := WithTop.coe_inj.mp (ht.symm.trans (two_val V))
      have m2 : 2≤m := by exact_mod_cast (show (2:ℚ)≤m by linarith)
      unfold Region.doublePole
      rw [ite_eq_left (rfl : (2:ℕ)=2),ite_eq_right (by omega : m≠1)]
      simp [Region.isPole,Region.content,q,hd]
    · have hd : d=0 := WithTop.coe_inj.mp (ht.symm.trans (by simpa [h] using two_order V))
      simp only [Region.doublePole,ite_eq_right h,Region.atPole]
      split <;> simp [Region.isPole,Region.content,q,hd]

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem ratio_minus {A B : E} (ha : V.ν (A^2)=0) (h : V.ν (A^2-B^2)=s) :
    V.ν (1-(B/A)^2)=s := by
  rw [div_pow,V.volte,V.ratio_depth ha,V.volte,h]

theorem double_section [CharZero E] {A B X Y : E} (hz : IsPrimitiveRoot z 12)
    (tr : traceCoord z∈F) (rat : ∃ r : ℚ, (B/A)^2=(r:E))
    (ma : A^2∈F) (mb : B^2∈F) (ha : V.ν (A^2)=0) (hb : V.ν (B^2)=0)
    (xx : X^6=A+B) (yy : Y^6=A-B)
    (hm : 0<m) (val : V.ν (A^2-B^2)=((m:ℚ):WithTop ℚ)) :
    Fits V F X Y (.doublePole p m) := by
  have ua : V.ν A=0 := by simpa using V.root (by decide) (V.unit ha)
  have ub : V.ν B=0 := by simpa using V.root (by decide) (V.unit hb)
  have mem : (B/A)^2∈F := by rw [div_pow];exact F.div_mem mb ma
  have v : V.ν (B/A)=0 := by simp only [V.div (V.unit ub) (V.unit ua),sub_self,WithTop.coe_zero]
  have t := ratio_minus ha val
  by_cases low : p=2 ∧ m=1
  · obtain ⟨rfl,rfl⟩ := low
    have eq : (X/Y)^6=cayley (B/A) := by
      simpa only [one_mul] using ratio_eq (V.nz (V.unit ua)) (one_pow 2) xx
        (show Y^6=1*(A-B) by rw [one_mul,yy])
    have g : V.ν (1-(B/A)^2)=((1:ℚ):WithTop ℚ) := by simpa using t
    obtain ⟨w,u,h⟩ := double_pole_low hz tr rat mem v g eq
    left;refine ⟨w,u,?_,h⟩
    have vy : V.ν (Y^6)=((1/2:ℚ):WithTop ℚ) := by
      rw [y_value ua (one_pow 2) (by rw [one_mul];exact yy),(pole_small g).2]
    rw [V.root (by decide) vy]
    change ((↑((1/2:ℚ)/↑(6:ℕ)):WithTop ℚ))=↑(1/12:ℚ)
    norm_num
  have ge : 2*(if p=2 then 1 else 0:ℚ)≤m := by
    split
    next h => norm_num;exact_mod_cast (by omega : 2≤m)
    next => simp
  rcases pole_large t (two_order V) ge with h|h
  · left;exact ⟨1,(double_high mem ua v (two_order V) h.2 t ge xx yy).2⟩
  · right
    apply double_high (B:=-B) _ ua _ (two_order V) _ _ ge _ _
    · rw [neg_div,neg_sq];exact mem
    · rw [neg_div,V.neg,v]
    · rw [neg_div,sub_neg_eq_add];exact h.2
    · rw [neg_div,neg_sq];exact t
    · rw [← sub_eq_add_neg,yy]
    · rw [sub_neg_eq_add,xx]

/-- Prime positions in the covers are expressed by the valuations of the
numerator, denominator and their difference in that order. -/
def Leg.matching (l : Leg) (dihedral : Bool) (a b c k : ℕ) : Prop :=
  match l with
  | .act => dihedral=false ∧ b=0 ∧ c=k
  | .pole => dihedral=false ∧ ((a=k ∧ b=0) ∨ (b=k ∧ a=0))
  | .doubleAct => dihedral=true ∧ ((a=k ∧ b=0) ∨ (b=k ∧ a=0))
  | .doublePole => dihedral=true ∧ a=0 ∧ b=0 ∧ c=k

namespace Test
variable (τ : Test) (t₀ : Triple)
def matchesPrime (p : ℕ) (l : Leg) (m : ℕ) :=
  l.matching τ.dihedral ((τ.num t₀).natAbs.factorization p)
    ((τ.den t₀).factorization p) ((τ.other t₀).factorization p) m

theorem left_match (h : t₀.b.factorization p=0) (h' : t₀.c.factorization p=0) :
    τ.matchesPrime t₀ p τ.left (t₀.a.factorization p) := by
  cases τ <;> simp [matchesPrime,Leg.matching,num,den,other,dihedral,left,h,h']

theorem right_match (h : t₀.a.factorization p=0) (h' : t₀.c.factorization p=0) :
    τ.matchesPrime t₀ p τ.right (t₀.b.factorization p) := by
  cases τ <;> simp [matchesPrime,Leg.matching,num,den,other,dihedral,right,h,h']

theorem sum_match (h : t₀.a.factorization p=0) (h' : t₀.b.factorization p=0) :
    τ.matchesPrime t₀ p τ.sum (t₀.c.factorization p) := by
  cases τ <;> simp [matchesPrime,Leg.matching,num,den,other,dihedral,sum,h,h']

end Test
end ABC3.Twelve

namespace ABC3.Twelve.Cover
open PrimeVal NumberField Period
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p n m : ℕ} {V : PrimeVal E p}
  {t : Triple} {τ : Test} (e : Cover E t τ)


omit [NumberField E] in
theorem difference :
    (τ.den t:E) - (τ.num t:E) = (τ.other t:E) := by
  simpa using congrArg (Int.cast (R:=E)) (τ.difference t)

theorem plus_r : e.X^6=e.r+e.u := e.plus.symm
theorem minus_r : e.Y^6=e.r-e.u := e.minus.symm

theorem r_mem (hd : τ.dihedral) : e.r^2 ∈ e.F.toSubfield := by
  rw [e.r_sq hd];exact natCast_mem _ _
theorem u_mem (hd : τ.dihedral) : e.u^2 ∈ e.F.toSubfield := by
  rw [e.u_sq hd];exact intCast_mem _ _

theorem present_fits (V : PrimeVal E p) {l : Leg} (hm : 0<m)
    (h : τ.matchesPrime t p l m) : Fits V e.F.toSubfield e.X e.Y (l.region p m) := by
  have a := V.int_order (τ.num_ne t)
  have b := V.nat_order (τ.den_pos t).ne'
  have c := V.nat_order (τ.other_pos t).ne'
  have d := difference (E:=E) (t:=t) (τ:=τ)
  unfold Test.matchesPrime at h
  cases l <;> simp only [Leg.matching] at h
  · obtain ⟨hd,hb,hc⟩ := h
    obtain ⟨r,u⟩ := e.cyclicEq (by simp [hd])
    apply cyclic_section e.prim hm
    · rw [r];exact intCast_mem _ _
    · rw [u];exact natCast_mem _ _
    · rw [u,b,hb];simp
    · rw [u,r,d,c,hc]
  · obtain ⟨hd,h⟩ := h
    obtain ⟨r,u⟩ := e.cyclicEq (by simp [hd])
    rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
    · left;refine ⟨1,pole_section ?_ ?_ ?_ ?_⟩
      · rw [r];exact intCast_mem _ _
      · rw [u];exact natCast_mem _ _
      · rw [u,b,hb];simp
      · rw [r,a,ha]
    · right;refine ⟨atPole_ispole _ _ _,pole_section ?_ ?_ ?_ ?_⟩
      · rw [u];exact natCast_mem _ _
      · rw [r];exact intCast_mem _ _
      · rw [r,a,ha];simp
      · rw [u,b,hb]
  · obtain ⟨hd,h⟩ := h
    rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
    · apply two_section e.prim hm (one_pow 2) (e.r_mem hd) (e.u_mem hd) _ _ e.plus_r
      · rw [one_mul,e.minus_r]
      · rw [e.r_sq hd,b,hb];simp
      · rw [e.u_sq hd,a,ha]
    · apply two_section e.prim hm (show (-1:E)^2=1 by ring) (e.u_mem hd) (e.r_mem hd)
      · rw [e.u_sq hd,a,ha];simp
      · rw [e.r_sq hd,b,hb]
      · rw [add_comm,e.plus_r]
      · rw [e.minus_r];ring
  · obtain ⟨hd,ha,hb,hc⟩ := h
    apply double_section e.prim e.trace_mem _ (e.r_mem hd) (e.u_mem hd) _ _ e.plus_r e.minus_r hm
    · rw [e.r_sq hd,e.u_sq hd,d,c,hc]
    · refine ⟨(τ.num t:ℚ)/(τ.den t:ℚ),?_⟩
      rw [div_pow,e.u_sq hd,e.r_sq hd];push_cast;rfl
    · rw [e.r_sq hd,b,hb];simp
    · rw [e.u_sq hd,a,ha];simp

end
end ABC3.Twelve.Cover

