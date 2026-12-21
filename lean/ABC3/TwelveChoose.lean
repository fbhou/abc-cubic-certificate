import ABC3.TwelveRegions

namespace ABC3.Twelve
open Period Period.Slot PrimeVal
variable {E R K : Type} [Field E] [CommRing R] [Field K] {P : Slot R K}
  {V : PrimeVal E 2} {L : Lift V P} {F : Subfield E} {s t b c d u v : ℚ}
  {x y z w : E} {k n : ℕ}

theorem choose4 (hz : IsPrimitiveRoot z 12) (hs : 0<s) (a : V.ν (x^12-1)=s) :
    ∃ w : E, w^12=1 ∧ ∃ u t : ℚ, 0<u ∧ 0<t ∧
    V.ν ((x/w)^6-1)=u ∧ V.ν (x/w-1)=t ∧ s=branch 2 u ∧ u=branch 2 t := by
  have h := hz.pow (a:=6) (b:=2) (by decide) rfl
  rw [show 12=6*2 by decide,pow_mul] at a
  obtain ⟨i,u,hu,f,fu⟩ := V.wild_choice h hs a
  rw [pow_right_comm,← V.ratio_depth (by rw [V.ν.map_pow,V.z_unit hz,nsmul_zero]),← div_pow] at f
  obtain ⟨j,t,ht,g,gt⟩ := V.wild_choice h hu
    (x:=(x/z^i)^3) (by rw [← pow_mul];exact f)
  rw [show (z^6)^j = ((z^2)^j)^3 by rw [pow_right_comm (z^2),← pow_mul z 2]] at g
  have hh := hz.pow (a:=4) (b:=3) (by decide) rfl
  have e := V.z_unit hz (2*j)
  rw [pow_mul] at e
  obtain ⟨w,q,r⟩ := V.choose_simple hh (by decide) (by decide) e ht
    (x:=x/z^i) g
  have w6 : w^6=1 := by
    rw [show 6=3*2 by decide,pow_mul,q,← pow_mul,pow_right_comm (z^2) j,← pow_mul z 2,show 2*(3*2)=12 by decide,hz.pow_eq_one,one_pow]
  refine ⟨z^i*w,?_,u,t,hu,ht,?_,?_,fu,gt⟩
  · rw [mul_pow,pow_right_comm,hz.pow_eq_one,one_pow,one_mul,show 12=6*2 by rfl,pow_mul,w6,one_pow]
  · rw [← div_div,div_pow _ w,w6,div_one];exact f
  · rw [← div_div];exact r

end ABC3.Twelve
