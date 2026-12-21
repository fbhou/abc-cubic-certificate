import ABC3.Weighted

/-! Calculus in S[1/T] up to the third power of the evaluation kernel. -/
namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {x y z : R} {a b c u v w r s t : ℚ}

def Pair (P : Slot R K) (x : R) (a b : ℚ) : Prop :=
  ∃ A B C : R, P.Fil a A ∧ P.Fil b B ∧ x = A + P.η*(B+P.η*C)

theorem Fil.pow (h : P.Fil a x) (n : ℕ) : P.Fil (n*a) (x^n) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul,fil_zero] using P.S.one_mem
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h

theorem Fil.jet (h : P.Fil a x) (b c : ℚ) : P.Jet x a b c :=
  ⟨x,0,0,0,h,P.fil_vanish _,P.fil_vanish _,by simp⟩

theorem Fil.pair (h : P.Fil a x) (b : ℚ) : P.Pair x a b :=
  ⟨x,0,0,h,P.fil_vanish _,by simp⟩

theorem Jet.add (f : P.Jet x a b c) (g : P.Jet y a b c) : P.Jet (x+y) a b c := by
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := f
  obtain ⟨E,F,G,H,hE,hF,hG,rfl⟩ := g
  exact ⟨_,_,_,D+H,hA.add hE,hB.add hF,hC.add hG,by ring⟩

theorem Jet.neg (f : P.Jet x a b c) : P.Jet (-x) a b c := by
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := f
  exact ⟨_,_,_,-D,hA.neg,hB.neg,hC.neg,by ring⟩

theorem Jet.sub (f : P.Jet x a b c) (g : P.Jet y a b c) : P.Jet (x-y) a b c := by
  rw [sub_eq_add_neg];exact f.add g.neg

theorem Jet.mul (f : P.Jet x a b c) (g : P.Jet y u v w)
    (hr : r ≤ a+u) (hs : s ≤ a+v) (hs' : s ≤ b+u)
    (ht : t ≤ a+w) (ht' : t ≤ b+v) (ht'' : t ≤ c+u) : P.Jet (x*y) r s t := by
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := f
  obtain ⟨E,F,G,H,hE,hF,hG,rfl⟩ := g
  refine ⟨_,_,_,A*H+B*G+C*F+D*E + P.η*(B*H+C*G+D*F +
    P.η*(C*H+D*G+P.η*(D*H))), (hA.mul hE).weaken hr,
    ((hA.mul hF).weaken hs).add ((hB.mul hE).weaken hs'),
    (((hA.mul hG).weaken ht).add ((hB.mul hF).weaken ht')).add ((hC.mul hE).weaken ht''),?_⟩
  ring

theorem Jet.right (f : P.Jet x a b c) (g : P.Fil u y) :
    P.Jet (x*y) (a+u) (b+u) (c+u) := by
  obtain ⟨A,B,C,D,hA,hB,hC,rfl⟩ := f
  exact ⟨_,_,_,D*y,hA.mul g,hB.mul g,hC.mul g,by ring⟩

theorem Jet.pair (h : P.Jet x a b c) : P.Pair x a b := by
  obtain ⟨A,B,C,D,hA,hB,_,rfl⟩ := h
  exact ⟨_,_,C+P.η*D,hA,hB,rfl⟩

theorem Jet.peel (h : P.Jet (P.η*x) a b c) (hab : b ≤ a) : P.Pair x b c := by
  obtain ⟨A,B,C,D,hA,hB,hC,e⟩ := h
  have z : P.θ A = 0 := by simpa [P.vanish] using (congrArg P.θ e).symm
  obtain ⟨E,hE,H⟩ := hA.divide z
  refine ⟨_,_,D, (hE.weaken hab).add hB,hC,P.regular ?_⟩
  dsimp only
  rw [e,H];ring

theorem Jet.congr (h : P.Jet x a b c) (eq : P.η^3 ∣ y-x) : P.Jet y a b c := by
  obtain ⟨A,B,C,D,hA,hB,hC,e⟩ := h
  obtain ⟨u,h⟩ := eq
  refine ⟨A,B,C,D+u,hA,hB,hC,?_⟩
  rw [show y=x+P.η^3*u by rw [← h];ring,e];ring

theorem Pair.weaken (h : P.Pair x a b) (ha : u ≤ a) (hb : v ≤ b) : P.Pair x u v := by
  obtain ⟨A,B,C,hA,hB,rfl⟩ := h
  exact ⟨_,_,C,hA.weaken ha,hB.weaken hb,rfl⟩

theorem Pair.atLeast (h : P.Pair x a b) : P.At a x := by
  obtain ⟨A,B,C,hA,_,rfl⟩ := h
  exact hA.atLeast.congr (by rw [eval_add_eta])

theorem Pair.add (h : P.Pair x a b) (g : P.Pair y a b) : P.Pair (x+y) a b := by
  obtain ⟨A,B,C,hA,hB,rfl⟩ := h
  obtain ⟨D,E,F,hD,hE,rfl⟩ := g
  exact ⟨_,_,C+F,hA.add hD,hB.add hE,by ring⟩

theorem Pair.sub (h : P.Pair x a b) (g : P.Pair y a b) : P.Pair (x-y) a b := by
  obtain ⟨A,B,C,hA,hB,rfl⟩ := h
  obtain ⟨D,E,F,hD,hE,rfl⟩ := g
  exact ⟨_,_,C-F,hA.sub hD,hB.sub hE,by ring⟩

theorem Pair.right (h : P.Pair x a b) (g : P.Fil u y) :
    P.Pair (x*y) (a+u) (b+u) := by
  obtain ⟨A,B,C,hA,hB,rfl⟩ := h
  exact ⟨_,_,C*y,hA.mul g,hB.mul g,by ring⟩

theorem Pair.peel (h : P.Pair (P.η*x) a b) (hab : b ≤ a) : P.At b x := by
  obtain ⟨A,B,C,hA,hB,e⟩ := h
  have z : P.θ A = 0 := by simpa [P.vanish] using (congrArg P.θ e).symm
  obtain ⟨E,hE,H⟩ := hA.divide z
  have eq : x=E+B+P.η*C := P.regular (by dsimp only;rw [e,H];ring)
  exact ((hE.weaken hab).add hB).atLeast.congr (by rw [eq,eval_add_eta])

theorem At.splitFull (h : P.At a x) (full : P.Full) :
    ∃ A B, P.Fil a A ∧ x = A + P.η*B := by
  obtain ⟨u,hu,eq⟩ := h.lift
  obtain ⟨v,hv⟩ := full.dvd (x:=x-u) (by rw [map_sub,eq,sub_self])
  exact ⟨u,v,hu, by rw [← hv];ring⟩

end ABC3.Period.Slot

