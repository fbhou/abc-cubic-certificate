import ABC3.RootJet
namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {x y z : R} {s t b c a d h : ℚ}

/-- Taylor coefficients through order two with absolute depth s and
relative losses b and c. -/
def Decay (P : Slot R K) (x : R) (s b c : ℚ) := P.Jet x s (s-b) (s-c)

theorem Decay.val (f : P.Decay x s b c) : P.At s x := Jet.constant f

theorem Decay.weaken (f : P.Decay x s b c) (h0 : t ≤ s) (h1 : t-a ≤ s-b)
    (h2 : t-d ≤ s-c) : P.Decay x t a d := Jet.weaken f h0 h1 h2

theorem Decay.add (f : P.Decay x s b c) (g : P.Decay y s b c) :
    P.Decay (x+y) s b c := Jet.add f g

theorem Decay.neg (f : P.Decay x s b c) : P.Decay (-x) s b c := Jet.neg f

theorem Decay.sub (f : P.Decay x s b c) (g : P.Decay y s b c) :
    P.Decay (x-y) s b c := Jet.sub f g

theorem Decay.mul (f : P.Decay x s b c) (g : P.Decay y t b c) (bc : 2*b ≤ c) :
    P.Decay (x*y) (s+t) b c := by
  exact Jet.mul f g le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Decay.mul_unit (f : P.Decay x s b c) (g : P.Jet y 0 0 0) (hb : 0 ≤ b)
    (hc : b ≤ c) : P.Decay (x*y) s b c :=
  Jet.mul f g (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem Decay.pow (f : P.Decay x s b c) (k : ℕ) (bc : 2*b ≤ c) :
    P.Decay (x^k) (k*s) b c := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact (P.fil_zero.mpr P.S.one_mem).jet _ _
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul f bc

theorem Decay.divide (full : P.Full) (f : P.Decay x s b c) (g : P.Decay z t b c)
    (ex : P.ord x = s) (eq : x*y=z) (hb : 0 ≤ b) (hc : 2*b ≤ c) :
    P.Decay y (t-s) b c := by
  subst z
  obtain ⟨u,hu,eq⟩ := (g.val.of_mul ex).lift
  have rhs := Jet.sub g ((Jet.right f hu).weaken (a':=t) (b':=t-b) (c':=t-c)
    (by linarith) (by linarith) (by linarith))
  have z : P.At (2*s-t) (0:R) := by simp [At]
  refine implicit_jet full hu eq.symm (Jet.pair f) ex z ?_ (by linarith) (by linarith) (by linarith)
  rw [mul_zero,add_zero,mul_sub]
  exact rhs.weaken (by linarith) (by linarith) (by linarith)

theorem Decay.inv (full : P.Full) (f : P.Decay x s b c)
    (ex : P.ord x = s) (eq : x*y=1) (hb : 0 ≤ b) (hc : 2*b ≤ c) :
    P.Decay y (-s) b c := by
  rw [← zero_sub s]
  exact f.divide full ((P.fil_zero.mpr P.S.one_mem).jet _ _) ex eq hb hc

theorem Jet.split (full : P.Full) (f : P.Jet x 0 0 0) (v : P.At s x) (hs : 0 ≤ s) :
    P.Jet x s 0 0 := by
  obtain ⟨u,hu,eq⟩ := v.lift
  obtain ⟨w,h⟩ := full.dvd (x:=x-u) (by rw [map_sub,eq,sub_self])
  have r := f.sub ((hu.weaken hs).jet _ _)
  rw [h] at r
  obtain ⟨a,b,c,h1,h2,e⟩ := r.peel le_rfl
  refine ⟨u,a,b,c,hu,h1,h2,?_⟩
  rw [← e,← h];ring

theorem Jet.one (P : Slot R K) : P.Jet 1 0 0 0 := (P.fil_zero.mpr P.S.one_mem).jet _ _
theorem Jet.nat (P : Slot R K) (n : ℕ) : P.Jet n 0 0 0 :=
  (P.fil_zero.mpr (natCast_mem P.S n)).jet _ _

theorem Jet.pow0 (f : P.Jet x 0 0 0) (k : ℕ) : P.Jet (x^k) 0 0 0 := by
  induction k with
  | zero => rw [pow_zero];exact Jet.one _
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul f (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

theorem Jet.mul0 (f : P.Jet x 0 0 0) (g : P.Jet y 0 0 0) : P.Jet (x*y) 0 0 0 :=
  f.mul g (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem Jet.inv0 (full : P.Full) (f : P.Jet x 0 0 0) (ex : P.ord x=0) (eq : x*y=1) :
    P.Jet y 0 0 0 := by
  have w : P.Decay x 0 0 0 := by simpa [Decay] using f
  simpa [Decay] using w.inv full (by simpa using ex) eq le_rfl (by norm_num)

end ABC3.Period.Slot

