import ABC3.SievePrim
namespace ABC3.Sieve
variable {t : Triple} {A B C D u v y z n : ℕ} {b : Window} {s : Bool}


/-- Congruence for the current column, whose second entry is positive
or zero. The first entry has the sign recorded by s. -/
def linked (t : Triple) (D : ℕ) (s : Bool) (u y : ℕ) :=
  (D:ℤ) ∣ (u:ℤ)*t.c + (if s then (y:ℤ)*t.a else -((y:ℤ)*t.a))

theorem move (f : linked t D s u y) (g : linked t D (!s) v z) :
    linked t D s (u%v) (y+u/v*z) := by
  have e : (↑(u%v):ℤ)+(↑(u/v):ℤ)*v = u := by exact_mod_cast Nat.mod_add_div' u v
  have e' : (↑(u%v):ℤ)=(u:ℤ)-↑(u/v)*v := eq_sub_of_add_eq e
  cases s <;> simp only [linked,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
      Nat.cast_add,Nat.cast_mul,e'] at f g ⊢
  all_goals
    convert dvd_sub f (dvd_mul_of_dvd_right g ((u/v:ℕ):ℤ)) using 1
    ring

theorem next_det (h : D=u*z+v*y) : D=v*(y+u/v*z)+(u%v)*z := by
  linear_combination (norm:=ring) h + z*(Nat.mod_add_div' u v).symm

theorem next_bound (h : D=u*z+v*y) (small : 2*t.a*t.c<D)
    (fail : D≤factor s*u*t.c) : factor (!s)*t.a*z<D := by
  by_contra! f
  have eq : factor s * factor (!s)=2 := by cases s <;> decide
  have g := Nat.mul_le_mul fail f
  have q : u*z ≤ D := by omega
  rw [show factor s*u*t.c*(factor (!s)*t.a*z) =
    (factor s*factor (!s))*t.a*t.c*(u*z) by ring,eq] at g
  exact (Nat.mul_lt_mul_of_pos_right small (by omega : 0<D)).not_ge
    (g.trans (Nat.mul_le_mul_left _ q))

theorem primitive (h : D=u*z+v*y) (pos : 0<D) (g : linked t D true v z)
    (eq : u*t.c=y*t.a) : u=t.a ∧ y=t.c := by
  have d : D∣v*t.c+z*t.a := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [linked,ite_true,Nat.cast_add,Nat.cast_mul] using g
  obtain ⟨k,hk⟩ := d
  have ha : t.a=k*u := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [show D*(k*u)=u*(D*k) by ring,← hk]
    rw [h]
    linear_combination (norm:=ring) v*eq.symm
  have hc : t.c=k*y := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [show D*(k*y)=y*(D*k) by ring,← hk]
    rw [h]
    linear_combination (norm:=ring) z*eq
  have u₀ := Nat.eq_one_of_dvd_coprimes t.ac ⟨_,ha⟩ ⟨_,hc⟩
  rw [u₀,one_mul] at ha hc
  exact ⟨ha.symm,hc.symm⟩

end ABC3.Sieve
