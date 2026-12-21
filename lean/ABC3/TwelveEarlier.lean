import ABC3.TwelveContact
namespace ABC3.Twelve
def contactSize (p s : ℕ) := if s=0 then delta p else step p

theorem step_le_delta (p : ℕ) : step p ≤ delta p := by
  by_cases h : p=2
  · subst p;norm_num [step,delta,ram]
  · simp [delta,h]

theorem step_le_contact (p s : ℕ) : step p ≤ contactSize p s := by
  unfold contactSize
  split
  · exact step_le_delta _
  · exact le_rfl

open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem divide_at (h : V.At t x) (hy : V.ν y=s) : V.At (t-s) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]; exact h.mul (V.inv hy).ge

end ABC3.Twelve
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  (H : Completion e.fields p v)


theorem prior_iff (i : Label) (u : Lag) :
    H.prior i u ↔ u.earlier i ∧ follows p (u.power p) i u.label :=
  and_congr_right fun _ => paired_iff H i u.label u.s

theorem prior_upper {i : Label} {u : Lag} (h : H.prior i u) :
    H.contact (e.localPi p) 0 u.s i u.label=contactSize p u.s := by
  obtain ⟨a,b⟩ := (prior_iff H i u).mp h
  unfold Completion.contact
  split
  next q =>
    have w : i ≠ u.label := by
      unfold Lag.earlier at a
      intro e
      rw [e] at a;omega
    rw [contactSize,ite_eq_left q.symm]
    apply inertia_sep H w
    rwa [Lag.power,← q,pow_zero] at b
  next a => rw [ramification H,Nat.zero_sub,pow_zero,div_one,contactSize,ite_eq_right (Ne.symm a)];rfl

theorem prior_cross {i : Label} {u w : Lag}
    (a : H.prior i u) (b : H.prior i w) (n : u≠w) :
    H.contact (e.localPi p) u.s w.s u.label w.label ≤ delta p := by
  unfold Completion.contact
  split
  next q =>
    have ne : u.label≠w.label := by intro h;apply n;cases u;cases w;congr
    apply le_of_eq
    apply inertia_sep H ne
    have c := (prior_iff H i u).mp a |>.2
    have d := (prior_iff H i w).mp b |>.2
    unfold follows at c d ⊢
    unfold Lag.power at c d
    rw [q] at c
    rw [mul_one]
    exact Nat.ModEq.cancel_right_of_coprime
      ((H.V.prime.coprime_iff_not_dvd.mpr (conductor_spec H.V.prime).2.2).pow_left w.s).symm
      ((Nat.ModEq.symm c).trans d)
  next =>
    rw [ramification H]
    apply le_trans _ (step_le_delta p)
    exact div_le_self (ram_spec H.V.prime).2.2.1.le
      (one_le_pow₀ (by exact_mod_cast H.V.pos : (1:ℚ) ≤ p))

variable {H} {i : Label} (O : H.Orbit (e.localPi p) i P)
theorem gen_value {u : Lag} (h : H.prior i u) :
    O.lift.view.ν (P.θ (O.gen u))=(contactSize p u.s:WithTop ℚ) := by
  rw [← prior_upper H h];exact O.upper u h

theorem gen_min {u : Lag} (h : H.prior i u) :
    P.At (step p) (O.gen u) :=
  (WithTop.coe_le_coe.mpr (step_le_contact p u.s)).trans (gen_value O h).ge

theorem gen_cross {u w : Lag} (a : H.prior i u) (b : H.prior i w) (n : u≠w) :
    O.lift.view.ν (O.low u (O.gen w)) ≤ (delta p:WithTop ℚ) := by
  change P.v _ ≤ _
  rw [O.cross u a w b n,WithTop.coe_le_coe]
  exact prior_cross H a b n

theorem power_reduction {u : Lag} (hu : H.prior i u) (X : P.S) :
    O.lift.view.At (step p) (P.θ X - (O.low u X)^u.power p) := by
  have g := O.congruent (uniform H) hu X
  rw [ramification H] at g;exact g

theorem prior_eval {u : Lag} (hu : H.prior i u) (X : P.S) {r : ℚ}
    (a : O.lift.view.At r (O.low u X)) :
    P.At (min (step p) (u.power p*r)) X := by
  have g := O.carry (uniform H) hu X a
  rw [ramification H] at g;exact g

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  {H : Completion e.fields p v} {i : Label} (O : H.Orbit (e.localPi p) i P)


variable {S : Finset Lag} {u : Lag} {a : ℚ}

theorem prior_dvd (w : Lag) (hw : H.prior i w) {x y : P.S}
    (h : O.lift.view.ν (O.low w y) ≤ O.lift.view.ν (O.low w x))
    (n : O.low w y ≠ 0) : ∃ z : P.S, O.low w x=O.low w (y*z) := by
  let V := O.lift.view
  obtain ⟨r,hr⟩ := V.exists_val n
  have a : V.At r (O.low w x) := hr.ge.trans h
  have b := divide_at a hr
  rw [sub_self,PrimeVal.At,WithTop.coe_zero] at b
  obtain ⟨z,hz⟩ := O.onto w hw _ b
  exact ⟨z,by rw [map_mul,hz,mul_div_cancel₀ _ n]⟩

theorem prior_isolate (good : ∀ w∈S, H.prior i w) (ha : 0 ≤ a) (hu : u ∈ S)
    (X : P.S) (val : O.lift.view.At (a/u.power p+((S.card-1:ℕ):ℚ)*delta p) (O.low u X)) :
    ∃ Z : P.S, O.low u X=O.low u Z ∧ P.At a Z ∧
      ∀ w∈S, w≠u → O.low w Z=0 := by
  let β : P.S := ⟨P.T a,P.bracket _ ha⟩
  let B := β*(∏ w ∈ S.erase u, O.gen w)
  have f : O.lift.view.ν (O.low u B) ≤
      ((a/u.power p+((S.card-1:ℕ):ℚ)*delta p:ℚ):WithTop ℚ) := by
    have m : O.lift.view.ν (O.low u β) = ((a/u.power p:ℚ):WithTop ℚ) :=
      O.shift u (good u hu) a ha
    rw [show B=β*(∏ w ∈ S.erase u,O.gen w) from rfl,map_mul,O.lift.view.ν.map_mul,
      map_prod,O.lift.view.prod,m,WithTop.coe_add]
    apply add_le_add le_rfl
    have k := sum_le_card_nsmul (S.erase u) (fun w => O.lift.view.ν (O.low u (O.gen w)))
      (delta p:WithTop ℚ) (fun w h => gen_cross O (good u hu)
        (good w (mem_erase.mp h).2) (mem_erase.mp h).1.symm)
    rw [card_erase_of_mem hu,← WithTop.coe_nsmul,nsmul_eq_mul] at k
    exact k
  obtain ⟨z,hz⟩ := prior_dvd O u (good u hu) (x:=X) (y:=B) (f.trans val)
    (O.lift.view.ν.ne_top_iff.mp (lt_of_le_of_lt f (WithTop.coe_lt_top _)).ne)
  refine ⟨B*z,hz,?_,?_⟩
  · have g : P.Fil a β := P.fil_bracket _
    exact ((g.right (∏ w ∈ S.erase u,O.gen w).property).right z.property).atLeast
  · intro w hw ne
    have g : O.gen w ∣ ∏ j ∈ S.erase u,O.gen j := dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hw⟩)
    exact (O.ker w (good w hw) _).mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g _) _)

/-- Simultaneous low equations with the loss of k−1 contacts, in the
valuation units of the distinguished slot. -/
theorem joint_bound (good : ∀ u∈S, H.prior i u) (ha : 0≤a) (limit : a≤S.card*step p)
    (X : P.S) (val : ∀ u∈S,
    O.lift.view.At (a/u.power p+((S.card-1:ℕ):ℚ)*delta p) (O.low u X)) :
    P.At a X := by
  have chooseX := fun u hu => prior_isolate O good ha (u:=u) hu X (val u hu)
  choose! Z hZ hV hW using chooseX
  have zero (u) (hu : u ∈ S) : O.low u (X-∑ w∈S, Z w)=0 := by
    rw [map_sub,map_sum,sum_eq_single_of_mem u hu,hZ u hu,sub_self]
    intro w hw ne
    exact hW w hw u hu ne.symm
  obtain ⟨r,eq⟩ := Joint.kernels S O.low O.gen (fun u h => O.ker u (good u h))
    (fun u h w g n => O.lift.view.ν.ne_top_iff.mp
      (lt_of_le_of_lt (gen_cross O (good u h) (good w g) n) (WithTop.coe_lt_top _)).ne) _ zero
  let V := O.lift.view
  let T := P.θ.comp P.S.subtype
  have all : V.At a (T (∑ u∈S, Z u)) := by
    rw [map_sum]
    exact V.sum_at S _ (fun u h => hV u h)
  have W : V.At a (T (∏ u∈S, O.gen u)) := by
    rw [PrimeVal.At,map_prod,V.prod]
    have c : (∑ _∈S, (step p:WithTop ℚ))≤∑ u∈S, V.ν (T (O.gen u)) :=
      sum_le_sum fun u h => gen_min O (good u h)
    apply le_trans _ c
    rw [sum_const,← WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_le_coe]
    exact limit
  have g : V.At a (T X) := by
    rw [show X = (∏ u∈S,O.gen u)*r+∑ u∈S,Z u by rw [← eq,sub_add_cancel],
      map_add,map_mul]
    exact (W.right (O.high_at r)).add all
  exact g

end Cover
end
end ABC3.Twelve

