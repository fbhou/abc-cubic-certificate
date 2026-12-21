import ABC3.Implicit

namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {x a : R} {t s e d v b c u w : ℚ} {n : ℕ}

theorem at_choose (he : P.ord n = e) (h₂ : P.ord 2 = v) :
    P.At (e-v) (n.choose 2:R) := by
  have m : 2 * n.choose 2 = n * (n-1) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq n 1
  have h : P.At e ((2:R)*(n.choose 2)) := by
    rw [show (2:R)*(n.choose 2)=(n:R)*(↑(n-1:ℕ):R) by simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (Nat.cast (R:=R)) m]
    simpa only [add_zero] using (show P.At e (n:R) from he.ge).mul
      (integral_at (natCast_mem P.S (n-1)))
  exact h.of_mul h₂

theorem regular_root (full : P.Full) (_hn : 2 ≤ n)
    (he : P.ord (n:R) = 0) (val : P.ord x = 0) (jet : P.Jet (x^n) 0 0 0) :
    P.Jet x 0 0 0 := by
  obtain ⟨a,ha,eq⟩ := (show P.At 0 x by simp [At, val]).lift
  obtain ⟨u,h⟩ := expansion x a n
  have ev : P.ord a = 0 := by unfold ord; rw [eq];exact val
  have I := P.fil_zero.mp ha
  have hM : P.At 0 (↑(n.choose 2) * a^(n-2) + (x-a)*u) :=
    (integral_at (P.S.mul_mem (natCast_mem P.S _) (P.S.pow_mem I _))).strip
      (by rw [map_mul,map_sub,eq,sub_self,zero_mul])
  have D := P.S.mul_mem (natCast_mem P.S n) (P.S.pow_mem I (n-1))
  have p := (P.fil_zero.mpr D).pair 0
  have dv : P.ord ((n:R)*a^(n-1)) = ((0:ℚ):WithTop ℚ) := by simp [ord_mul,he,ord_pow (show P.ord a=(↑(0:ℚ):WithTop ℚ) by simpa using ev)]
  refine implicit_jet full ha eq.symm p dv hM ?_ le_rfl le_rfl (by norm_num)
  rw [← h,zero_add]
  exact jet.sub ((P.fil_zero.mpr (P.S.pow_mem I _)).jet _ _)

end ABC3.Period.Slot

