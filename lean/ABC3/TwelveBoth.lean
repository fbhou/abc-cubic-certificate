import ABC3.TwelveOdd
namespace ABC3.Twelve
open Period Period.Slot PrimeVal
variable {E : Type} [Field E] {V : PrimeVal E 2} {F : Subfield E}
  {x y z w : E} {s t a b c d v : ℚ} {m n : ℕ}

theorem cayley_two {V : PrimeVal E 2}
    (v : V.ν y=t) (ht : 0<t) (j : CoeffBound V F y t 1 3) :
    V.ν (cayley y-1) = ((t+1:ℚ):WithTop ℚ) ∧ CoeffBound V F (cayley y-1) (t+1) 1 3 := by
  have w := V.unit (nonzero_one v ht)
  rw [cayley_first (V.nz w)]
  refine ⟨by rw [V.div (V.mul (two_val V) v) w,sub_zero,add_comm],?_⟩
  intro R K _ _ P L B
  have f := j L B
  have g := (L.one.decay (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)≤3)).sub
    (f.weaken ht.le (by linarith) (by linarith))
  have h : L.D (2:E) 1 1 3 := by
    have q := B.precise_two
    exact q.weaken le_rfl (by norm_num) (by norm_num)
  simpa only [add_comm 1 t,sub_zero] using (h.mul f (by norm_num)).div g w (by norm_num) (by norm_num)


theorem both_two {V : PrimeVal E 2} {ε : E} (hz : IsPrimitiveRoot z 12) (he : ε^2=1)
    (hm : 0<m) (val : V.ν y=((m/2:ℚ):WithTop ℚ)) (mem : y^2 ∈ F)
    (eq : x^6=ε*cayley y) :
    ∃ w : E, w^12=1 ∧ (Region.both 2 m).holds V F x w := by
  have ht : 0 < (m/2:ℚ) := by positivity
  have a : x^12=(cayley y)^2 := by
    rw [show 12=6*2 by rfl,pow_mul,eq,mul_pow,he,one_mul]
  have v : V.ν (x^12-1)=((m/2+2:ℚ):WithTop ℚ) := by
    rw [a,cayley_depth (two_val V) val ht,mul_one]
  have c : CoeffBound V F y (m/2) 1 3 := fun _ B => B.p_square mem val
  obtain ⟨v₀,j⟩ := cayley_two val ht c
  obtain ⟨w,h,u,t,u₀,t₀,v₁,v₂,r,k⟩ := choose4 hz (by positivity) v
  rw [branch_min V.prime] at r k
  norm_num at r k
  have eq₁ : u=m/2+1 := by grind
  have ei : ((x/w)^3)^2=cayley y := by
    rw [← pow_mul]
    have t : ((x/w)^6)^2=(cayley y)^2 := by
      rw [← pow_mul,show 6*2=12 by rfl,scaled_power x h,a]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with q|q
    · exact q
    · rw [q,show -cayley y-1= -2-(cayley y-1) by ring] at v₁
      rw [V.ν.map_sub_eq_of_lt_left (by rw [V.neg,two_val,v₀,WithTop.coe_lt_coe];linarith),V.neg,two_val,
        WithTop.coe_inj] at v₁
      exfalso;linarith
  rw [← ei] at j
  have val' := close_power (n:=3) v₂ t₀ (by decide)
  refine ⟨w,h,?_⟩
  rw [Region.both,ite_eq_right (by decide : ¬(2:ℕ)≥5),ite_eq_left rfl]
  split
  next h =>
    subst m
    have tc : t=3/4 := by norm_num at eq₁;grind
    subst t
    refine ⟨v,v₂,close_bound (n:=3) (by decide) v₂ t₀ (by norm_num) (by norm_num) ?_,by simp⟩
    exact peel_square j val' t₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  next h =>
    have f : (2:ℚ)≤m := by exact_mod_cast (by omega : 2≤m)
    have tc : t=m/2 := by grind
    subst t
    refine ⟨v,v₂,close_bound (n:=3) (by decide) v₂ t₀ (by norm_num) (by norm_num) ?_,by simp⟩
    exact peel_square j val' t₀ (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by linarith)

variable {p : ℕ} {V : PrimeVal E p}

theorem dihedral_shift {ε : E} (hz : IsPrimitiveRoot z 12) (he : ε^2=1)
    (hm : 0<m) (val : V.ν y=((m/2:ℚ):WithTop ℚ)) (mem : y^2 ∈ F)
    (eq : x^6=ε*cayley y) : ∃ w : E, w^12=1 ∧ (Region.both p m).holds V F x w := by
  by_cases h : p=2
  · subst p;exact both_two hz he hm val mem eq
  apply both_odd hz h hm val mem
  rw [show 12=6*2 by rfl,pow_mul,eq,mul_pow,he,one_mul]

end ABC3.Twelve

