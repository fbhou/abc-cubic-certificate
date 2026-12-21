import ABC3.SieveColumns
namespace ABC3.Sieve
variable {t : Triple} {A B C D u v y z n : ℕ} {b : Window} {s : Bool}


theorem forced (h : D=u*z+v*y) (pos : 0<D)
    (f : linked t D s u y) (g : linked t D (!s) v z)
    (first : factor s*t.a*y<D) (second : factor s*u*t.c<D)
    (ok : s || point b u y) (fit : b.includes t) (sm : t.c<2^215) :
    t.Cubic := by
  cases s
  · rw [linked,ite_eq_right (by decide : ¬false=true)] at f
    simp only [factor,Bool.false_eq_true,ite_false,one_mul] at first second
    rw [mul_comm t.a] at first
    rw [← Nat.cast_mul,← Nat.cast_mul] at f
    have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs f (by omega)
    obtain ⟨rfl,rfl⟩ := primitive h pos g (by omega)
    exact by_contra fun bad => no_point prim_eq sm fit bad (by simpa using ok)
  · rw [linked,ite_eq_left rfl,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at f
    rw [factor,ite_eq_left rfl,mul_assoc,mul_comm t.a] at first
    rw [factor,ite_eq_left rfl,mul_assoc] at second
    have ne : 0<u*t.c+y*t.a := by
      have a := t.ha
      have c := t.hc
      by_cases v : u=0
      · rw [v,zero_mul,zero_add] at h
        have : 0<y := Nat.pos_of_mul_pos_left (h ▸ pos)
        positivity
      · have : 0<u := Nat.pos_of_ne_zero v
        positivity
    exact False.elim (by have := Nat.le_of_dvd ne (Int.natCast_dvd_natCast.mp f);omega)

theorem scan_sound (small : 2*t.a*t.c<D) (fit : b.includes t) (sm : t.c<2^215)
    (h : D=u*z+v*y) (f : linked t D s u y) (g : linked t D (!s) v z)
    (incoming : factor s*t.a*y<D) (q : scan b D n s u y v z) : t.Cubic := by
  induction n generalizing s u y v z with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at q
    obtain ⟨a,b'⟩ := Bool.and_eq_true_iff.mp q
    by_cases done : factor s*u*t.c<D
    · exact forced h (by omega) f g incoming done a fit sm
    have bad : ¬factor s*u*b.high<D :=
      fun e => done ((Nat.mul_le_mul_left _ fit.2.1).trans_lt e)
    simp only [bad,decide_false,Bool.false_or] at b'
    refine ih (next_det h) g ?_ (next_bound h small (le_of_not_gt done)) b'
    rw [Bool.not_not]
    exact move f g

theorem start_divides (fa : A∣t.a) (fb : B∣t.b) (fc : C∣t.c)
    (a : A∣v) (h : B∣v+C) : linked t (A*B*C) true v C := by
  rw [linked,ite_eq_left rfl,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.natCast_dvd_natCast]
  obtain ⟨w,hw⟩ := fc
  rw [hw,show v*(C*w)+C*t.a=(v*w+t.a)*C by ring]
  apply mul_dvd_mul_right
  apply (t.cop.of_dvd fa fb).mul_dvd_of_dvd_of_dvd (dvd_add (dvd_mul_of_dvd_left a w) fa)
  apply (Nat.dvd_add_iff_left fb).mpr
  rw [add_assoc,t.add,hw,← add_mul]
  exact dvd_mul_of_dvd_left h w

theorem lattice_sound (sm : t.c<2^215) (fit : b.includes t) (small : 2*t.a*t.c<A*B*C)
    (fa : A∣t.a) (fb : B∣t.b) (fc : C∣t.c) (test : lattice b A B C v) : t.Cubic := by
  simp only [lattice,Bool.and_eq_true,decide_eq_true_eq,← Nat.dvd_iff_mod_eq_zero] at test
  obtain ⟨⟨a,h⟩,w⟩ := test
  apply scan_sound (s:=false) small fit sm _ _ (start_divides fa fb fc a h) _ w
  · ring
  · rw [linked,ite_eq_right (by decide : ¬false=true),Nat.cast_zero,zero_mul,neg_zero,add_zero,
      ← Nat.cast_mul,Int.natCast_dvd_natCast]
    exact mul_dvd_mul_left _ fc
  · rw [mul_zero];omega
end ABC3.Sieve
