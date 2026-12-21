import ABC3.SieveRow
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}


def spanOK (l h least most : ℕ) :=
  decide (0<h ∧ h^scale*2^least≤2^(160*scale) ∧
     (if l=0 then 215*scale≤most else 2^(160*scale)≤l^scale*2^most))

theorem high_scale {x u : ℕ} (x0 : 0<x)
    (k : x^scale*2^u≤2^(160*scale)) : height x + u≤160*scale := by
  have b := bits_mono (Nat.mul_pos (pow_pos x0 _) (pow_pos (by decide : (0:ℕ)<2) _)) k
  rw [bits_mul (pow_pos x0 _) (pow_pos (by decide) _),bits_pow,bits_pow,bits_pow,
    bits_two,mul_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at b
  exact b

theorem low_scale {x u : ℕ} (x0 : 0<x)
    (k : 2^(160*scale)≤x^scale*2^u) : 160*(scale:ℝ) ≤ height x+u := by
  have b := bits_mono (pow_pos (by decide : (0:ℕ)<2) _) k
  rw [bits_mul (pow_pos x0 _) (pow_pos (by decide) _),bits_pow,bits_pow,bits_pow,
    bits_two,mul_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at b
  exact b

theorem heights {l h least most x : ℕ} (a : spanOK l h least most)
    (x0 : 0<x) (lo : l*t.c ≤ x*2^160) (hi : x*2^160 ≤ h*t.c)
    (sm : t.c<2^215) :
    least ≤ height t.c-height x ∧ height t.c-height x ≤ most := by
  obtain ⟨u,v,k⟩ := of_decide_eq_true a
  have z : 0<(2:ℕ)^160 := by positivity
  have b := height_grow (Nat.mul_pos x0 z) hi
  rw [height_mul x0 z,height_mul u t.hc,height_pow,height_two,Nat.cast_ofNat] at b
  constructor
  · linarith only [b,high_scale u v]
  split at k
  next e =>
    have y := height_grow t.hc sm.le
    rw [height_pow,height_two,Nat.cast_ofNat] at y
    have w : 215*(scale:ℝ)≤most := by exact_mod_cast k
    linarith only [w,height_nonneg x0,y]
  next e =>
    have a := Nat.pos_of_ne_zero e
    have w := height_grow (Nat.mul_pos a t.hc) lo
    rw [height_mul a t.hc,height_mul x0 z,height_pow,height_two,Nat.cast_ofNat] at w
    linarith only [w,low_scale a k]

def correct (z : Sector) (count l h : ℕ) :=
  decide (z.left ≤ 2^160 ∧ z.right ≤ 2^160) &&
    spanOK z.left z.right z.al z.ah &&
    spanOK (2^160-z.right) (2^160-z.left) z.bl z.bh &&
    (List.range h).all (fun i =>
      decide (i<l) ||
      (decide (z.left ≤ edge i ∧ edge (i+1) ≤ z.right) &&
         (List.range count).all (fun k => usable i k z)))

structure Basis (P : Prices) (count : ℕ) : Prop where
  verified : P.good
  rows : P.rows=byId
  valid : ∀ i, i<P.count → (P.data i).id<count
  values : ∀ k, k<count → rowOK k

variable {l h count : ℕ}
def current (kit : Basis P count) (v : correct z count l h)
    (f : Twelve.Five t) (sm : t.c<2^215) (bad : ¬t.Cubic)
    (il : l ≤ i) (ih : i<h) (b : cell t i) : Model t P z := by
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨u,y⟩,a⟩,c⟩,all⟩ := v
  obtain ⟨g,w⟩ := Bool.and_eq_true_iff.mp
    ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr ih))).resolve_left
      (by simp [il]))
  obtain ⟨lm,hm⟩ := of_decide_eq_true g
  have m : z.left*t.c≤t.a*2^160 := by
    rw [Nat.mul_comm t.a];exact (Nat.mul_le_mul_right _ lm).trans b.1
  have n : t.a*2^160≤z.right*t.c := by
    rw [Nat.mul_comm t.a];exact b.2.trans (Nat.mul_le_mul_right _ hm)
  have ah := heights a t.ha m n sm
  have bh := heights (t:=t) c t.hb (by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    have e := Nat.add_mul t.a t.b (2^160)
    rw [t.add] at e
    rw [Nat.mul_comm (2^160) t.c,e,Nat.add_comm (t.a*2^160)]
    exact Nat.add_le_add_left n _) (by
    rw [Nat.sub_mul,Nat.le_sub_iff_add_le (Nat.mul_le_mul_right _ u)]
    have e := Nat.add_mul t.a t.b (2^160)
    rw [t.add] at e
    rw [Nat.mul_comm (2^160) t.c,e,Nat.add_comm (t.a*2^160)]
    exact Nat.add_le_add_left m _) sm
  refine ⟨bad,sm,m,n,ah.1,ah.2,bh.1,bh.2,factors t,fun e r => valid_atom r,
    unique_names t,even_name t,all_weight t,full_factors t,?_⟩
  intro idx hi
  have r := kit.valid _ hi
  dsimp only
  rw [kit.rows]
  exact brings f b (kit.values _ r) (List.all_eq_true.mp w _ (List.mem_range.mpr r))

theorem verified_sector {T : List Key} (inv : Inventory T)
    (kit : Basis P count) (v : correct z count l h)
    (low : Trace T P z [root 36 51] []) (mid : Trace T P z [root 51 215] [])
    (f : Twelve.Five t) (big : 2^36≤t.c) (sm : t.c<2^215)
    (il : l ≤ i) (ih : i<h) (b : cell t i) : t.Cubic := by
  by_contra bad
  let M := current kit v f sm bad il ih b
  rcases le_total t.c (2^51) with a|a
  · exact low.reject inv kit.verified big a M
  · exact mid.reject inv kit.verified a sm.le M

end
end ABC3.Sieve
