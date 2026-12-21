import ABC3.TwelveEnergy
import ABC3.TwelveTransforms
import ABC3.TwelvePanels
namespace ABC3.Twelve.ArchBound
open ABC3.Directed Real NumberField
def top (τ : Test) (k j i : ℕ) :=
  let p := atCell k
  max 1 (num τ p.grid (p.roots τ j) (Horner.data j i) j i)

def base (τ : Test) (k i : ℕ) := denom τ (atCell k).grid i

def estimate (τ : Test) (k : ℕ) (a : Strip) :=
  mulRat (fastLog (top τ k a.j a.i) (base τ k a.i))
    (a.k * 100 * (a.h-a.l)) (a.l*a.h)

def bill (τ : Test) (k j : ℕ) := (total (τ.shape.bands j) (estimate τ k)).hi
def cost (τ : Test) (k : ℕ) := (names.map (bill τ k)).sum

noncomputable section
variable {E : Type} [Field E] [NumberField E] {t : Triple} {τ : Test} {k : ℕ}

theorem strip_mass {a : Strip} (ha : 0<a.l) (u : a.l<a.h) :
    0≤a.mass ∧ a.mass/2= (↑(a.k*100*(a.h-a.l):ℕ):ℝ)/↑(a.l*a.h:ℕ) := by
  have hh := ha.trans u
  have g : a.mass/2= (↑(a.k*100*(a.h-a.l):ℕ):ℝ)/↑(a.l*a.h:ℕ) := by
    rw [Strip.mass,Nat.cast_mul,Nat.cast_sub u.le]
    push_cast;field_simp;ring
  have m : 0≤a.mass/2 := by rw [g]; positivity
  exact ⟨by linarith only [m],g⟩

theorem strip_cost (e : Cover E t τ) (use : τ.uses t k)
    (a : Strip) (h : a∈τ.shape.all) :
    S*(a.mass*e.height a.j a.i-a.height*log t.c) ≤ (estimate τ k a).hi := by
  have hk := Test.applicable _ use
  obtain ⟨ha,u,hj,_⟩ := τ.shape.band_info a h
  have hp : 0<top τ k a.j a.i := Nat.succ_le_iff.mp (le_max_left 1 _)
  have hd : 0<base τ k a.i := den_pos (cell_good hk) _ _
  have f : e.height a.j a.i ≤ ((a.i:ℝ)+a.j/12)*log t.c +
      log ((top τ k a.j a.i:ℝ)/base τ k a.i)/2 := by
    apply mark_upper e hj
    intro g
    have b := Table.strip_listed _ h
    refine (arc g b (cell_good hk) use.2.2 (power_good hk τ hj) (Horner.correct b)).trans ?_
    have := ca t
    apply mul_le_mul_of_nonneg_left _ (by unfold scale;positivity)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)
  have w := (has_fast hp hd).mulRat (a.k * 100 * (a.h-a.l)) (Nat.mul_pos ha (ha.trans u))
  apply le_trans _ w.2
  apply mul_le_mul_of_nonneg_left _ positive.le
  obtain ⟨m,r⟩ := strip_mass ha u
  rw [mul_div_right_comm,← r,Strip.height]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left f m]

theorem sum_flat {α β : Type} (s : List α) (f : α → List β) (g : β → ℝ) :
    ((s.flatMap f).map g).sum=(s.map fun j => ((f j).map g).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

theorem list_sub {α : Type} (s : List α) (f g : α → ℝ) :
    (s.map f).sum-(s.map g).sum=(s.map (fun a => f a-g a)).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons,List.sum_cons,← ih];ring

theorem excess (e : Cover E t τ) (use : τ.uses t k) :
    S*(e.marks.cost τ.shape.bands-τ.shape.d*log t.c) ≤ cost τ k := by
  change S*((τ.shape.all.map (fun a => a.mass*e.height a.j a.i)).sum-
    (τ.shape.all.map Strip.height).sum*log t.c) ≤ _
  rw [← List.sum_map_mul_right,list_sub,← List.sum_map_mul_left]
  apply le_trans (List.sum_le_sum (fun a h => strip_cost e use a h))
  change ((names.flatMap τ.shape.bands).map (fun a => (↑(estimate τ k a).hi:ℝ))).sum ≤ _
  rw [sum_flat,cost,Int.cast_list_sum,List.map_map]
  apply List.sum_le_sum
  intro j _
  simp [Function.comp_def,bill,total,Int.cast_list_sum]

theorem ceiling (e : Cover E t τ) (use : τ.uses t k) :
    S*(e.ceiling-τ.shape.d*log t.c) ≤ (cost τ k:ℝ) + Energy.cap τ.shape τ.realCircle := by
  unfold Cover.ceiling
  linarith only [excess e use,Energy.upper τ]

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve.ArchBound
open ABC3.Directed Real

def chargeBox (τ : Test) (G : Cell) :=
  match τ with
  | .C => zero
  | .D => divide (fastLog (G.D^2) (G.L*(G.D-G.L))) 2
  | .X => divide (fastLog G.D (G.D-G.H)) 2
  | _ => fastLog G.D (G.D-G.H)
def ratioCost (τ : Test) (k : ℕ) := mul τ.shape.muBox (chargeBox τ (atCell k).grid)

def room : Profile → ℤ
  | .first => 9870380000000000
  | .second => 12999623000000000

def fits (τ : Test) (k : ℕ) (a : ℤ) : Bool :=
  decide (1000000*(a+Energy.cap τ.shape τ.realCircle+room τ.shape+(ratioCost τ k).hi)
    ≤ (mul (point (τ.src.fee k+295)) two).lo)

set_option maxRecDepth 4096 in
theorem better_cells : ∀ k : Fin 40,
    let g := (atCell k.val).grid
    2*g.H ≤ g.D ∧ (5≤k.val → 0<g.L) := by decide +kernel

noncomputable section
variable {t : Triple} {τ : Test} {k : ℕ}
def supplement (τ : Test) (G : Cell) : ℝ :=
  match τ with
  | .C => 0
  | .D => log (↑(G.D^2:ℕ)/↑(G.L*(G.D-G.L):ℕ))/2
  | .X => log (↑G.D/↑(G.D-G.H:ℕ))/2
  | _ => log (↑G.D/↑(G.D-G.H:ℕ))

theorem supplement_has (use : τ.uses t k) :
    (chargeBox τ (atCell k).grid).has (supplement τ (atCell k).grid) := by
  let G := (atCell k).grid
  have a := Test.applicable _ use
  have hd : 0<G.D := (Cell.ok (cell_good a)).1
  have le : 2*G.H ≤ G.D := (better_cells ⟨k,a⟩).1
  have lh : G.L ≤ G.H := (Cell.ok (cell_good a)).2.1
  have b := has_fast hd (show 0<G.D-G.H by omega)
  cases τ
  · exact b
  · exact has_zero
  · simpa only [supplement,chargeBox,Nat.cast_ofNat] using b.divide (by decide : 0<2)
  · exact b
  · have hL : 0<G.L := (better_cells ⟨k,a⟩).2 use.1
    have c := (has_fast (show 0<G.D^2 by positivity)
      (show 0<G.L*(G.D-G.L) from Nat.mul_pos hL (by omega))).divide (by decide : 0<2)
    simpa only [supplement,chargeBox,Nat.cast_ofNat] using c

theorem complement_log (t : Triple) :
    log t.c-log t.b=log (1/(1-ratio t)) := by
  have b : 0<(t.b:ℝ) := by exact_mod_cast t.hb
  have a : 0<1-ratio t := by linarith [ratio_upper t]
  rw [← log_div (ca t).ne' b.ne']
  congr 1
  rw [div_eq_div_iff b.ne' a.ne',mul_comm,comp_mul,one_mul]

theorem supplement_le (use : τ.uses t k) :
    log t.c-τ.measuredHeight t ≤ supplement τ (atCell k).grid := by
  let G := (atCell k).grid
  have a := Test.applicable _ use
  have hd : 0<G.D := (Cell.ok (cell_good a)).1
  have le : 2*G.H ≤ G.D := (better_cells ⟨k,a⟩).1
  have lh : G.L ≤ G.H := (Cell.ok (cell_good a)).2.1
  have g : (G.L:ℝ)/G.D ≤ ratio t ∧ ratio t ≤ (G.H:ℝ)/G.D := Cell.bounds (cell_good a) use.2.2
  have x : 0<1-ratio t := by linarith [ratio_upper t]
  have f : log t.c-log t.b ≤ log ((G.D:ℝ)/↑(G.D-G.H:ℕ)) := by
    rw [complement_log,Nat.cast_sub (by omega : G.H≤G.D)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ x (sub_pos.mpr (by exact_mod_cast (by omega : G.H<G.D)))]
    have h := (le_div_iff₀ (by positivity)).mp g.2
    linarith
  have neg (h : 5≤k) : log t.c-((1:ℝ)/2*log t.a+1/2*log t.b) ≤
      log (↑(G.D^2:ℕ)/↑(G.L*(G.D-G.L):ℕ))/2 := by
    have hL : 0<G.L := (better_cells ⟨k,a⟩).2 h
    have d : (0:ℝ)<G.D := by exact_mod_cast hd
    have y := ratio_pos t
    have v : 0 < (G.L:ℝ)/G.D := by positivity
    have t1 := ratio_upper t
    have mon : G.L/(G.D:ℝ)*(1-G.L/G.D) ≤ ratio t*(1-ratio t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr g.1)
        (show 0≤1-ratio t-G.L/G.D by linarith [g.1])]
    have m : 0 < (G.L/(G.D:ℝ))*(1-G.L/G.D) := mul_pos v (by linarith [g.1])
    have e : 1/((G.L/(G.D:ℝ))*(1-G.L/G.D)) =
        ↑(G.D^2:ℕ)/(↑(G.L*(G.D-G.L):ℕ):ℝ) := by
      rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (lh.trans (by omega)),one_sub_div d.ne']
      have p : (0:ℝ)<G.L := by positivity
      have d' : 0 < (G.D:ℝ)-G.L := sub_pos.mpr (by exact_mod_cast (by omega : G.L<G.D))
      field_simp
    have l := log_le_log (one_div_pos.mpr (mul_pos y x)) (one_div_le_one_div_of_le m mon)
    rw [e,one_div,log_inv,log_mul y.ne' x.ne'] at l
    have g₁ := complement_log t
    rw [one_div,log_inv] at g₁
    rw [ratio,log_div (by exact_mod_cast t.ha.ne') (ca t).ne'] at l
    unfold ratio at g₁
    linarith only [l,g₁]
  change _ ≤ supplement τ G
  cases τ
  all_goals simp [supplement,Test.measuredHeight,Test.left,Test.right,Test.sum,Leg.weight]
  all_goals first | linarith only [f] | (have n := neg use.1;push_cast at n;linarith only [n])

theorem ratio_hi (use : τ.uses t k) :
    S*(τ.shape.mu*(log t.c-τ.measuredHeight t)) ≤ (ratioCost τ k).hi :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (supplement_le use) τ.shape.mu_pos.le)
    ABC3.Directed.positive.le).trans (τ.shape.mu_enclosure.mul (supplement_has use)).2

end
end ABC3.Twelve.ArchBound

namespace ABC3.Twelve
open ABC3.Directed NumberField Real

def ExpenseBound (P : Profile) (bonus : ℕ → ℝ) :=
  ∀ L : Finset ℕ, network ⊆ L → (∀ p∈L, Nat.Prime p) →
     S*expenses P L bonus ≤ ArchBound.room P

namespace ArchBound
variable {τ : Test}

theorem fee_of_check {bonus : ℕ → ℝ} (fee : ExpenseBound τ.shape bonus)
    (check : ∀ k, τ.start ≤ k → k<τ.stop → ∃ a : ℤ, cost τ k ≤ a ∧ fits τ k a) :
    FeeBounds τ bonus := by
  intro E _ _ _ t k e use L hL h
  obtain ⟨a,b,c⟩ := check k use.1 use.2.1
  have g : S*(e.ceiling - τ.shape.d * log t.c + expenses τ.shape L bonus +
        τ.shape.mu*(log t.c-τ.measuredHeight t)) ≤
      (a:ℝ)+Energy.cap τ.shape τ.realCircle+room τ.shape+(ratioCost τ k).hi := by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add ((ceiling e use).trans
      (add_le_add (Int.cast_le.mpr b) le_rfl)) (fee L hL h)) (ratio_hi use)
  have ct := of_decide_eq_true c
  have u := ((has_point (τ.src.fee k+295)).mul has_two).1
  have w := le_trans (Int.cast_le.mpr ct) u
  push_cast at w
  apply le_of_mul_le_mul_left _ ABC3.Directed.positive
  linarith only [g,w]

end ArchBound
end ABC3.Twelve

