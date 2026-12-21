import ABC3.Jet
namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {x y a D M : R} {t b c e d m : ℚ}

theorem At.pow (h : P.At t x) (k : ℕ) : P.At (k*t) (x^k) := by
  induction k with
  | zero => simp [At]
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

theorem At.strip (h : P.At t x) (z : P.θ y=0) : P.At t (x+y) :=
  h.congr (by rw [map_add,z,add_zero])

theorem ord_pow (h : P.ord x = t) (k : ℕ) : P.ord (x^k) = ((k*t:ℚ):WithTop ℚ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ord_mul,ih,h,Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]

/-- Second order implicit lifting, including the correction from the
derivative's first coefficient. No division by the derivative in S is used. -/
theorem implicit_jet (full : P.Full)
    (ha : P.Fil t a) (hx : P.θ x = P.θ a)
    (hD : P.Pair D e d) (val : P.ord D = e) (hM : P.At m M)
    (RHS : P.Jet (D*(x-a)+(x-a)^2*M) (e+b) (e+b) (e+c))
    (bc : c ≤ b) (deriv : e+c ≤ d+b) (power : e+c ≤ 2*b+m) :
    P.Jet x t b c := by
  obtain ⟨Y,hY⟩ := full.dvd (x:=x-a) (by rw [map_sub,hx,sub_self])
  have H : P.Pair (D*Y + P.η*(Y^2*M)) (e+b) (e+c) := by
    refine Jet.peel (a:=e+b) ?_ (by linarith)
    rw [hY] at RHS
    convert RHS using 1; ring
  have q : P.At (e+b) (D*Y) := H.atLeast.congr (by rw [eval_add_eta])
  have h1 : P.At b Y := by simpa using q.of_mul val
  obtain ⟨z,u,hz,eq⟩ := h1.splitFull full
  have g := (H.sub ((hD.right hz).weaken le_rfl deriv))
  rw [show D*Y + P.η*(Y^2*M)-D*z = P.η*(D*u+Y^2*M) by rw [eq];ring] at g
  have hh := g.peel (by linarith)
  have m' := ((h1.pow 2).mul hM)
  rw [Nat.cast_ofNat] at m'
  have h2 := hh.sub (m'.weaken power)
  rw [add_sub_cancel_right] at h2
  have h3 : P.At c u := by simpa using h2.of_mul val
  obtain ⟨w,L,hw,hw'⟩ := h3.splitFull full
  refine ⟨a,z,w,L,ha,hz,hw,?_⟩
  rw [eq,hw'] at hY
  linear_combination hY

/-- Taylor polynomial valid in arbitrary characteristic, without factorial
denominators or a choice of divided powers. -/
theorem expansion (x a : R) (n : ℕ) :
    ∃ u : R, x^n - a^n =
      n*a^(n-1)*(x-a) + (x-a)^2*((n.choose 2:R)*a^(n-2)+(x-a)*u) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨x*u+(n.choose 2:R)*a^(n-2),?_⟩
    have e : n.choose 2 * a^(n-2) * a = (n.choose 2:R)*a^(n+1-2) := by
      by_cases hn : 2 ≤ n
      · rw [mul_assoc,← pow_succ,show n-2+1 = n+1-2 by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n<2)]; simp
    have e' : (n:R)*a^(n-1)*a=n*a^n := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,mul_assoc,← pow_succ]
    have eq : (n+1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [pow_succ x,pow_succ a,Nat.add_sub_cancel,eq]
    push_cast
    rw [show n+1-2=n-1 by omega] at e
    linear_combination x*h + (x-a)*e' + (x-a)^2*e

end ABC3.Period.Slot

