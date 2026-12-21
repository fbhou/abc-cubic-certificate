import ABC3.TwelveUniform

namespace ABC3.Twelve.Lift
open Period Period.Slot PrimeVal
variable {E R K : Type} [Field E] [CommRing R] [Field K] {p n : ℕ}
  {V : PrimeVal E p} {P : Slot R K} {L : Lift V P}
  {x y z : E} {t s a b c d e v : ℚ}


structure Base (L : Lift V P) (F : Subfield E) : Prop where
  coeff : L.Coeff F
  uniformizer : ∃ π ∈ F, V.ν π = (step p:WithTop ℚ)

variable {F : Subfield E} (B : L.Base F)

theorem Base.decay (B : L.Base F) (hx : x ∈ F) {k : ℕ}
    (val : V.ν x = (((k:ℚ)*step p):WithTop ℚ)) :
    L.D x (k*step p) (step p) (2*step p) := by
  obtain ⟨π,hπ,v⟩ := B.uniformizer
  have hp := (ram_spec V.prime).2.2.1.le
  refine uniform_power (B.coeff.jet hπ ((show V.At (step p) π from v.ge).weaken hp)) v hp
    (B.coeff.jet (F.div_mem hx (F.pow_mem hπ k)) ?_)
  unfold PrimeVal.At
  rw [V.div val (V.pow v k),sub_self]

theorem Base.int (B : L.Base F) (hx : x ∈ F) {k : ℕ}
    (val : V.ν x = ((k:ℚ):WithTop ℚ)) :
    L.D x k (step p) (2*step p) := by
  have eq : (↑(k*ram p):ℚ)*step p=k := by
    rw [Nat.cast_mul,mul_assoc,step,mul_one_div_cancel (by
      exact_mod_cast (ram_spec V.prime).1.ne'),mul_one]
  rw [← eq] at val ⊢
  exact B.decay hx val

theorem Base.half (B : L.Base F) (hx : x ∈ F) {k : ℕ} (hp : p=3)
    (val : V.ν x = ((k/2:ℚ):WithTop ℚ)) :
    L.D x (k/2) (step p) (2*step p) := by
  have eq : (↑(k*(ram p/2)):ℚ)*step p=k/2 := by
    subst p;norm_num [step,ram];ring
  rw [← eq] at val ⊢
  exact B.decay hx val

theorem Base.p_jet (B : L.Base F) : L.D (p:E) 1 (step p) (2*step p) := by
  simpa using B.int (natCast_mem F p) (k:=1) (by simpa using V.norm)

theorem Base.root {n : ℕ} (B : L.Base F) (hn : 2 ≤ n) (hx : x^n ∈ F)
    (h : ¬p∣n) (v : V.ν x=s) {k : ℕ} (hs : s*n= (k:ℚ)) :
    L.D x s (step p) (2*step p) := by
  have e : (n:ℚ)*s=k := by rw [mul_comm,hs]
  apply D.simple_root hn h _ v (ram_spec V.prime).2.2.1.le le_rfl
  rw [e]; exact B.int hx ((V.pow v n).trans (by rw [e]))

theorem Base.half_root (B : L.Base F) {k : ℕ} (hx : x^2 ∈ F) (hp : p=3)
    (val : V.ν x = ((k/2:ℚ):WithTop ℚ)) :
    L.D x (k/2) (step p) (2*step p) := by
  obtain ⟨π,hπ,v⟩ := B.uniformizer
  let l := k*(ram p/2)
  have eq : (l:ℚ)*step p=k/2 := by
    unfold l
    subst p;norm_num [step,ram];ring
  rw [← eq] at val ⊢
  have h0 := (ram_spec V.prime).2.2.1.le
  refine uniform_power (B.coeff.jet hπ ((show V.At (step p) π from v.ge).weaken h0)) v h0 ?_
  have unit : V.ν (x/π^l)=0 := by rw [V.div val (V.pow v l),sub_self,WithTop.coe_zero]
  have h2 : ¬p∣2 := by subst p;decide
  apply J.regular _ (V.abs_unit h2) unit (by decide)
  apply B.coeff.jet (by rw [div_pow];exact F.div_mem hx (F.pow_mem (F.pow_mem hπ _) _))
  exact (V.unit (by rw [V.ν.map_pow,unit,nsmul_zero])).ge

theorem Base.unit_root (B : L.Base F) (hx : x^2 ∈ F) (hp : ¬p∣2)
    (val : V.ν x = 0) : L.J x := by
  apply J.regular _ (V.abs_unit hp) val (by decide)
  exact B.coeff.jet hx (V.unit (by rw [V.ν.map_pow,val,nsmul_zero])).ge

end ABC3.Twelve.Lift

namespace ABC3.Twelve.Cover
open NumberField Period
variable {E R K : Type} [Field E] [NumberField E] [IsGalois ℚ E] [CommRing R] [Field K] {p : ℕ}
  {V : PrimeVal E p} {P : Slot R K} {L : Lift V P} {t : Triple} {τ : Test}
omit [IsGalois ℚ E] in
theorem base (e : Cover E t τ) (h : L.Coeff e.F.toSubfield) :
    L.Base e.F.toSubfield := ⟨h,e.uniformizer V⟩

omit [IsGalois ℚ E] in
theorem zeta_lift (e : Cover E t τ) (h : L.Coeff e.F.toSubfield) : L.J e.ζ := by
  apply Lift.zeta_jet e.prim
  have v := V.of_pow_one (by decide) e.prim.pow_eq_one
  apply h.jet (show traceCoord e.ζ ∈ e.F from IntermediateField.mem_adjoin_simple_self ℚ _)
  have hz : V.At 0 e.ζ := v.ge
  exact hz.add (by simpa [PrimeVal.At] using (V.inv v).ge)

end ABC3.Twelve.Cover

