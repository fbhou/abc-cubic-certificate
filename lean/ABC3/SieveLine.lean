import ABC3.SieveBalance
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}

variable {gain x : ℝ}

def Prices.good (P : Prices) := ∀ i, i<P.count → P.valid i

theorem used (h : useLine P s n) :
    index n<P.count ∧ s.r≤(P.data (index n)).r ∧
      (useA n=true → 0≤(P.data (index n)).a) :=
  (of_decide_eq_true h).2

theorem fresh_nonneg (v : d.valid r) (q : s.r≤d.r)
    (p : M.atoms.Perm (E++U)) (w : ∀ e∈U, s.unmarked e) :
    0≤(U.map (payment d r)).sum := by
  apply List.sum_nonneg
  intro _ h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
  exact payment_nonneg v (fresh_valid p m) ((w _ m).1.trans q)

theorem basic_line (ok : P.good) (h : i<P.count)
    (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds s.xs E)
    (a : gain ≤ (U.map (payment (P.data i) (P.rows (P.data i).id))).sum) :
    let d := P.data i
    let l := d.basic (P.rows d.id) z s
    3*(d.a:ℝ)*height t.a + l.slope*height t.c + 3*gain ≤ l.cap := by
  let d := P.data i
  let r := P.rows d.id
  have test : d.valid r := ok i h
  have v : d.three≤0 := of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
  have b := balance d r M.atoms M.prime
  rw [M.total,M.product,M.product,M.product] at b
  have ineq : (d.fixed r s.xs:ℝ)+gain ≤
      (M.atoms.map (payment d r)).sum+reserveCost d M.atoms := by
    rw [(p.map _).sum_eq,List.map_append,List.sum_append,Ticket.fixed]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    change gain≤(U.map (payment d r)).sum at a
    linarith only [reserve_bound M d v,marked_le d r f,a]
  have h₁ : (M.atoms.map (cost r)).sum ≤ (z.fee d.id:ℝ)*scale + r.d*height t.c := M.bills i h
  have adj := mul_le_mul_of_nonneg_left M.rad (Nat.cast_nonneg (α:=ℝ) d.w)
  change 3*(d.a:ℝ)*height t.a + (d.basic r z s).slope*height t.c +3*gain ≤ (d.basic r z s).cap
  rw [Ticket.basic]
  dsimp only [limb,select] at b
  push_cast
  linarith only [b,ineq,h₁,adj,up_ge d.b M.lowerB M.upperB]

theorem project (h : useLine P s n) (M : Model t P z)
    (k : (mass s.xs .a:ℝ)+x≤height t.a)
    (ineq : let d := P.data (index n)
            let l := d.basic (P.rows d.id) z s
            3*(d.a:ℝ)*height t.a + l.slope*height t.c + 3*gain ≤ l.cap) :
    let d := P.data (index n)
    let f := fetch P z s n
    (f.slope:ℝ)*height t.c + 3*gain +
      (if useA n then 3*(d.a:ℝ)*x else 0) ≤ f.cap := by
  let d := P.data (index n)
  dsimp only [fetch,Ticket.line]
  split
  next yes =>
    have u : (0:ℝ)≤d.a := by exact_mod_cast (used h).2.2 yes
    have b := mul_le_mul_of_nonneg_left k u
    unfold d at b
    push_cast
    dsimp only at ineq
    linarith only [ineq,b]
  next no =>
    push_cast
    dsimp only at ineq
    linarith only [ineq,up_ge (P.data (index n)).a M.lowerA M.upperA]

theorem necessary (ok : P.good) (h : s.fits M) (v : useLine P s n) :
    ((fetch P z s n).slope:ℝ)*height t.c ≤ (fetch P z s n).cap := by
  have k : (mass s.xs .a:ℝ)+0 ≤ height t.a := by rw [add_zero];exact h.mass_bound .a
  obtain ⟨l,u,E,U,p,f,w⟩ := h
  obtain ⟨i,r,_⟩ := used v
  have a := basic_line ok i p f (fresh_nonneg (d:=P.data (index n))
    (r:=P.rows (P.data (index n)).id) (ok _ i) r p w)
  simpa using project v M k a

end
end ABC3.Sieve
