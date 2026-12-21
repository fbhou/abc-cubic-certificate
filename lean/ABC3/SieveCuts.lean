import ABC3.SieveLine
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


theorem dismiss_sound (ok : P.good) (h : s.fits M) (g : dismiss P z s n) : False := by
  rcases Bool.or_eq_true_iff.mp g with a|a
  · have q : (s.h:ℝ)<s.l := by exact_mod_cast (of_decide_eq_true a : s.h<s.l)
    exact q.not_ge (h.1.trans h.2.1)
  obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp a
  have w : ((fetch P z s n).cap:ℝ)<(fetch P z s n).floor s :=
    Int.cast_lt.mpr (of_decide_eq_true b)
  exact w.not_ge ((down_le _ h.1 h.2.1).trans (necessary ok h v))

theorem trim_sound (ok : P.good) (h : s.fits M) {x : ℕ} {s' : State}
    (g : trim P z s n x=some s') : s'.fits M := by
  simp only [trim] at g
  split at g
  next hn =>
    obtain ⟨q,v⟩ := Bool.and_eq_true_iff.mp hn
    obtain ⟨nz,m⟩ := of_decide_eq_true v
    let f := fetch P z s n
    have tl : (f.slope:ℝ)*height t.c≤f.slope*(x:ℝ) :=
      (necessary ok h q).trans (by exact_mod_cast m)
    split at g
    next y =>
      obtain rfl := Option.some.inj g
      have b : (x:ℝ)≤height t.c := le_of_mul_le_mul_left (by rw [neg_mul,neg_mul];exact neg_le_neg tl) (neg_pos.mpr (show (f.slope:ℝ)<0 by exact_mod_cast y))
      exact ⟨by simpa using (max_le h.1 b),h.2⟩
    next y =>
      obtain rfl := Option.some.inj g
      have c : 0<f.slope := lt_of_le_of_ne (le_of_not_gt y) (Ne.symm nz)
      have b := le_of_mul_le_mul_left tl (show (0:ℝ)<f.slope by exact_mod_cast c)
      exact ⟨h.1,by simpa using (le_min h.2.1 b),h.2.2⟩
  next => contradiction

theorem area_sound (ok : P.good) (h : s.fits M) (g : areaOK P z s n) :
    2*t.a*t.c<divisor s.xs .a*divisor s.xs .b*divisor s.xs .c := by
  apply h.small_area
  let D := mass s.xs .a+mass s.xs .b+mass s.xs .c
  rcases Bool.or_eq_true_iff.mp g with a|a
  · have m : 2*(s.h:ℝ)+2*scale≤(D:ℝ)+z.al := by exact_mod_cast (of_decide_eq_true a)
    change _ ≤ (D:ℝ)
    linarith only [m,h.2.1,M.lowerA]
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  let d := P.data (index n)
  let r := P.rows d.id
  let b := d.basic r z s
  have c : (0:ℝ)<d.a := by exact_mod_cast (of_decide_eq_true v).1
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<3) c)
  have f : (b.cap:ℝ)-↑(down (b.slope-3*d.a) s.l s.h) + 3*d.a*(2*(scale:ℝ)) ≤
      3*d.a*(D:ℝ) := by exact_mod_cast (of_decide_eq_true v).2
  have k := down_le (b.slope-3*d.a) h.1 h.2.1
  push_cast at k
  obtain ⟨_,_,E,U,p,x,w⟩ := h
  obtain ⟨i,m,_⟩ := used u
  have j : 3*(d.a:ℝ)*height t.a + b.slope*height t.c + 3*0 ≤ b.cap :=
    basic_line ok i p x (fresh_nonneg (d:=d) (r:=r) (ok _ i) m p w)
  change _ ≤ _*(D:ℝ)
  linarith only [f,k,j]

theorem inspect_sound (ok : P.good) (h : s.fits M) {v : ℕ} (g : inspect P z s n v) : False := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp g
  exact M.bad (lattice_sound M.small h.window_ok (area_sound ok h a)
    (h.divides .a).1 (h.divides .b).1 (h.divides .c).1 c)

end
end ABC3.Sieve
