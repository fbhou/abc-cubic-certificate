import ABC3.TwelveTame

namespace ABC3.Twelve
open Period Period.Slot

variable {E R K : Type} [Field E] [CommRing R] [Field K] {P : Slot R K}
  {V : PrimeVal E 2} {L : Lift V P} {F : Subfield E} {s b c d u v : ℚ}
  {x y : E} {k n : ℕ}

theorem two_val (V : PrimeVal E 2) : V.ν 2=((1:ℚ):WithTop ℚ) := by simpa using V.norm

/-- Squaring a uniformizer gains half a unit of first-order precision. -/
theorem dyadic_square {a : R} (ha : a ∈ P.S) (h : P.At (1/2) a) (t : P.At 1 2) :
    P.Jet (a^2) 1 1 0 := by
  obtain ⟨A,B,hA,hB,eq⟩ := h.split ha (by norm_num)
  obtain ⟨U,Z,hU,hZ,q⟩ := t.split (ofNat_mem P.S 2) (by norm_num)
  have Y := P.S.mul_mem (hA.mem (by norm_num)) hB
  refine ⟨A^2,U*(A*B),Z*(A*B)+B^2,0,by simpa using hA.pow 2,hU.right Y,?_,?_⟩
  · rw [P.fil_zero]
    exact P.S.add_mem (P.S.mul_mem hZ Y) (P.S.pow_mem hB _)
  · rw [eq];linear_combination P.η*A*B*q

namespace Lift
variable (B : L.Base F)

theorem Base.precise_two (B : L.Base F) : L.D (2:E) 1 0 1 := by
  obtain ⟨π,hπ,a⟩ := B.uniformizer
  have w : V.ν π=((1/2:ℚ):WithTop ℚ) := by simpa [step,ram] using a
  have z : V.ν ((2:E)/π^2)=0 := by rw [V.div (two_val V) (V.pow w 2)];norm_num
  have u := B.coeff.jet (F.div_mem (ofNat_mem F 2) (F.pow_mem hπ _)) (V.unit z).ge
  have q := L.at_iff.mpr (show V.At 1 2 from (two_val V).ge)
  rw [map_ofNat] at q
  have d := dyadic_square
    (B.coeff π hπ ((show V.At (1/2) π from w.ge).weaken (by norm_num)))
    (L.at_iff.mpr w.ge) q
  have f : L.D (π^2) 1 0 1 := by rw [D,map_pow,Decay,sub_self,sub_zero];exact d
  have e := f.mul_unit u le_rfl (by norm_num)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 (V.nz w))] at e
  exact e

theorem Base.precise (B : L.Base F) (hx : x∈F) (w : V.ν x=((k:ℚ):WithTop ℚ)) :
    L.D x k 0 1 := by
  have z : V.ν (x/2^k)=0 := by rw [V.div w (V.pow (two_val V) k),mul_one,sub_self,WithTop.coe_zero]
  have u := B.coeff.jet (F.div_mem hx (F.pow_mem (ofNat_mem F 2) _)) (V.unit z).ge
  have e := (B.precise_two.pow k (by norm_num)).mul_unit u le_rfl (by norm_num)
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (V.nz (two_val V))),mul_one] at e
  exact e

theorem Base.wild (B : L.Base F) (hn : 2≤n) (w : V.ν (n:E)=((k:ℚ):WithTop ℚ))
    (val : V.ν x=s) (f : L.D (x^n) (n*s) 0 1) (k0 : 1≤k) :
    L.D x s k (2*(k:ℚ)+1) := by
  have h := (L.natural n).trans w
  have m : P.ord 2=((1:ℚ):WithTop ℚ) := by simpa using (L.natural 2).trans (by simpa using two_val V)
  have hd := B.precise (natCast_mem F n) w
  rw [D,map_natCast] at hd
  rw [D,map_pow] at f
  have g : (1:ℚ)≤k := by exact_mod_cast k0
  refine solve_root L.full hn h (at_choose h m) (Jet.pair hd) ((L.val x).trans val)
    (u:=0) (w:=-1) ?_ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simpa only [sub_zero,add_zero,sub_eq_add_neg,neg_zero] using (show P.Jet _ _ _ _ from f)

theorem Base.p_square (B : L.Base F) (hx : x^2∈F) (w : V.ν x=((k/2:ℚ):WithTop ℚ)) :
    L.D x (k/2) 1 3 := by
  have eq : ((2:ℕ):ℚ)*(k/2)=(k:ℚ) := by norm_num;ring
  have h := B.precise hx (k:=k) ((V.pow w 2).trans (by rw [eq]))
  simpa [show (2:ℚ)+1=3 by norm_num] using B.wild (n:=2) (by decide) (k:=1) (by simpa using two_val V) w (by rw [eq];exact h) (by decide)

end Lift
end ABC3.Twelve
