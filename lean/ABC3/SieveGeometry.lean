import ABC3.SieveMass
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}
variable {M : Model t P z} {e : Atom} {E U : List Atom} {xs : List Mark}


theorem fresh_mass (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds xs E) (a : e∈U) :
    (mass xs e.side:ℝ)+e.m*height e.p ≤ height (limb t e.side) := by
  obtain ⟨l,h,v⟩ := exposure e.side f
  have dv : e.p^e.m ∣ full e.side U := by simpa [part] using part_dvd e.side a
  have w : divisor xs e.side * e.p^e.m ∣ limb t e.side := by
    rw [← M.product,full_perm _ p,full_add]
    exact Nat.mul_dvd_mul h dv
  have pos := (fresh_valid p a).1.pos
  have b := height_grow (Nat.mul_pos l (pow_pos pos _)) (Nat.le_of_dvd (limb_pos _ _) w)
  rw [height_mul l (pow_pos pos _),height_pow] at b
  linarith

theorem fresh_root (p : M.atoms.Perm (E++U)) (f : List.Forall₂ Mark.holds xs E) (a : e∈U) :
    3*((roots xs:ℝ)+height e.p)≤height t.c := by
  have pos : 0≤((U.erase e).map fun u => height u.p).sum := by
    apply List.sum_nonneg
    intro _ h
    obtain ⟨u,w,rfl⟩ := List.mem_map.mp h
    exact height_nonneg (fresh_valid p (List.mem_of_mem_erase w)).1.pos
  have h := rad_left p f
  rw [((List.perm_cons_erase a).map _).sum_eq,List.map_cons,List.sum_cons] at h
  linarith only [pos,M.rad,h]

theorem State.fits.tight (h : s.fits M) : (s.tighten z).fits M := by
  refine ⟨?_,h.2⟩
  rw [tighten,minHeight]
  push_cast
  have axis (j) : (mass s.xs j:ℝ)+z.minimum j ≤ height t.c := by
    linarith only [M.low j,h.mass_bound j]
  exact max_le h.1 (max_le (max_le h.paid (axis .a))
    (max_le (axis .b) (h.mass_bound .c)))

theorem State.fits.window_ok (h : s.fits M) : (s.window z).includes t := by
  refine ⟨?_,?_,M.left,M.right⟩
  · apply (bits_le_iff (by exact (pow_pos (by decide : 0<2) (s.l/scale))) t.hc).mp
    change bits (2^(s.l/scale)) ≤ _
    rw [bits_pow,bits_two,mul_one]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<scale by norm_num [scale])
    exact le_trans (by exact_mod_cast Nat.mul_div_le s.l scale) h.1
  · apply (bits_le_iff t.hc (by exact pow_pos (by decide : 0<2) ((s.h+scale-1)/scale))).mp
    change _ ≤ bits (2^((s.h+scale-1)/scale))
    rw [bits_pow,bits_two,mul_one]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<scale by norm_num [scale])
    exact le_trans h.2.1 (by exact_mod_cast
      (show s.h≤scale*((s.h+scale-1)/scale) by unfold scale;omega))

theorem State.fits.small_area (h : s.fits M)
    (a : height t.a+height t.c+2*scale ≤
      ((mass s.xs .a+mass s.xs .b+mass s.xs .c:ℕ):ℝ)) :
    2*t.a*t.c<divisor s.xs .a*divisor s.xs .b*divisor s.xs .c := by
  by_contra! n
  obtain ⟨_,u,w⟩ := h.divides .a
  obtain ⟨_,v,x⟩ := h.divides .b
  obtain ⟨_,y,g⟩ := h.divides .c
  have m := height_grow (Nat.mul_pos (Nat.mul_pos u v) y) n
  rw [height_mul (Nat.mul_pos u v) y,height_mul u v,
    height_mul (Nat.mul_pos (by decide) t.ha) t.hc,height_mul (by decide) t.ha,height_two] at m
  push_cast at a
  linarith only [m,w,x,g,a,show (0:ℝ)<scale by norm_num [scale]]

end
end ABC3.Sieve
