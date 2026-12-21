import ABC3.TwelveBoth
namespace ABC3.Twelve
open Period Period.Slot PrimeVal
variable {E : Type} [Field E] {V : PrimeVal E 2} {F : Subfield E}
  {x y z w : E} {s t a b c d v : ℚ} {m n : ℕ}

variable [CharZero E]

theorem residue_two_den (V : PrimeVal E 2) (r : ℚ) (v : V.ν (r:E)=0) :
    ¬(2:ℤ) ∣ r.num ∧ ¬(2:ℤ) ∣ r.den ∧ V.ν (r.den:E)=0 := by
  have den := (Nat.cast_ne_zero (R:=E)).mpr r.den_nz
  have ne := V.nz (V.unit v)
  rw [Rat.cast_def] at v ne
  have eq : V.ν (r.num:E)=V.ν (r.den:E) := by
    have a := congrArg V.ν (div_mul_cancel₀ (r.num:E) den)
    rwa [V.ν.map_mul,v,zero_add,eq_comm] at a
  have hn : ¬2∣r.num.natAbs ∨ ¬2∣r.den := by
    by_contra! h
    exact (by decide : (2:ℕ)≠1) (Nat.eq_one_of_dvd_coprimes r.reduced h.1 h.2)
  have vd : V.ν (r.den:E)=0 := by
    rcases hn with h|h
    · rw [← eq,V.int_abs];exact V.abs_unit h
    · exact V.abs_unit h
  have odd {a : ℤ} (u : V.ν (a:E)=0) : ¬(2:ℤ)∣a := by
    rintro ⟨k,h⟩
    have w := (show V.At 1 2 from (two_val V).ge).right
      (show V.At 0 (k:E) by simpa [PrimeVal.At] using V.integer k)
    rw [h,Int.cast_mul,Int.cast_ofNat] at u
    have d := w.le (V.unit u)
    norm_num at d
  exact ⟨odd (eq.trans vd),odd (by rwa [Int.cast_natCast]),vd⟩

theorem dyadic_unramified (v : V.ν x=0) (h : V.At 0 ((x^2-1)/4)) (m : x^2∈F) :
    IntegralBound V F x := by
  let y := (x-1)/2
  have e : y^2+1*y=(x^2-1)/4 := by unfold y;ring
  have hy : V.At 0 y := by
    by_contra a
    have c : V.ν y < 0 := lt_of_not_ge (by simpa [PrimeVal.At] using a)
    have g : V.ν (y+1) = V.ν y := V.ν.map_add_eq_of_lt_left (by rwa [V.one])
    rw [← e,show y^2+1*y=y*(y+1) by ring,PrimeVal.At,V.ν.map_mul,g,WithTop.coe_zero] at h
    exact c.not_ge (h.trans (add_le_of_nonpos_right c.le))
  intro R K _ _ P L B
  have q : 2*y+1=x := by unfold y;ring
  have u := B.coeff.jet (F.div_mem (F.sub_mem m F.one_mem) (ofNat_mem F 4)) h
  have r := Lift.shifted_square hy L.one u e (by rw [q,v])
  have z := ((L.nat 2).mul r).add L.one
  rw [Nat.cast_ofNat,q] at z;exact z

theorem unit_square (hz : IsPrimitiveRoot z 12) (tr : traceCoord z∈F)
    (h : ∃ r : ℚ, y^2=(r:E)) (v : V.ν y=0) (m : y^2∈F) :
    IntegralBound V F y := by
  obtain ⟨r,hr⟩ := h
  have u : V.ν (r:E)=0 := by rw [←hr,V.ν.map_pow,v,nsmul_zero]
  obtain ⟨a,b,d⟩ := residue_two_den V r u
  have aux {w : E} (hw : V.ν w=0) (mem : w∈F) {n : ℤ} (h₁ : w^2=(n:E))
      (h₂ : (4:ℤ)∣r.num-n*r.den) : IntegralBound V F y := by
    have nw := V.nz (V.unit hw)
    have hy : V.ν (y/w)=0 := by rw [V.div (V.unit v) (V.unit hw),sub_self,WithTop.coe_zero]
    have f : V.At 0 (((y/w)^2-1)/4) := by
      obtain ⟨k,hk⟩ := h₂
      have e : (r.num:E)-(n:E)*r.den=4*k := by exact_mod_cast hk
      rw [div_pow,hr,Rat.cast_def]
      have nd := (Nat.cast_ne_zero (R:=E)).mpr r.den_nz
      rw [show ((r.num:E)/r.den/w^2-1)/4=(k:E)/(r.den*w^2) by
        rw [← h₁] at e;field_simp;linear_combination e]
      have g : V.ν (r.den*w^2)=0 := by rw [V.ν.map_mul,d,V.ν.map_pow,hw,nsmul_zero,add_zero]
      rw [div_eq_mul_inv,PrimeVal.At,V.near_mul (by simpa using V.inv (V.unit g))]
      simpa using V.integer k
    have g : IntegralBound V F (y/w) := dyadic_unramified hy f (by
      rw [div_pow];exact F.div_mem m (F.pow_mem mem _))
    intro R K _ _ P L B
    have q := (g L B).mul (B.coeff.jet mem (V.unit hw).ge)
    rwa [div_mul_cancel₀ _ nw] at q
  have hh : (4:ℤ)∣r.num-1*r.den ∨ (4:ℤ)∣r.num-3*r.den := by omega
  rcases hh with o|o
  · intro R K _ _ P L B
    exact aux V.one F.one_mem (n:=1) (by norm_num) o L B
  · intro R K _ _ P L B
    exact aux (trace_unit V hz) tr (n:=3) (by rw [trace_square hz];norm_num) o L B

end ABC3.Twelve
