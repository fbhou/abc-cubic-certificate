import ABC3.TwelveFields

namespace ABC3.Twelve
open NumberField Finset Interpolation
noncomputable section

def factor (j i : ℕ) := (range (i+1)).gcd (fun k => (rawA 12 j i k).natAbs)
def coeff (j i k : ℕ) := rawA 12 j i k / (factor j i:ℤ)

theorem factor_dvd {j i k : ℕ} (hk : k ≤ i) : (factor j i : ℤ) ∣ rawA 12 j i k :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (f:=fun k => (rawA 12 j i k).natAbs)
    (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem factor_ne {j : ℕ} (hj : 0 < j) (hn : j < 12) (i : ℕ) : factor j i ≠ 0 := by
  intro h
  have v := factor_dvd (j:=j) (Nat.zero_le i)
  rw [h,Nat.cast_zero,zero_dvd_iff] at v
  exact (raw_positive hj hn (Nat.zero_le i)).ne' v

theorem factor_mul {j i k : ℕ} (hk : k ≤ i) :
    (factor j i:ℤ)*coeff j i k = rawA 12 j i k := Int.mul_ediv_cancel' (factor_dvd hk)

theorem coeff_pos {i j k : ℕ} (hj : 0 < j) (hn : j < 12) (hk : k ≤ i) :
    0 < coeff j i k := by
  apply pos_of_mul_pos_right _ (Int.natCast_nonneg (factor j i))
  rw [factor_mul hk]
  exact raw_positive hj hn hk

variable {E : Type} [Field E]
def hom (j i : ℕ) (x y : E) :=
  ∑ k ∈ range (i+1), (coeff j i k:E)*x^k*y^(i-k)

theorem hom_map {F : Type} [Field F] (φ : E →+* F) (j i : ℕ) (x y : E) :
    φ (hom j i x y) = hom j i (φ x) (φ y) := by simp [hom]

theorem hom_scale (j i : ℕ) (x y u : E) :
    hom j i (x*u) (y*u) = hom j i x y*u^i := by
  rw [hom,hom,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  have le : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_pow,mul_pow,show u^i = u^k*u^(i-k) by rw [← pow_add,Nat.add_sub_of_le le]]
  ring

theorem hom_forward (j i : ℕ) (x : E) :
    (factor j i:E)*hom j i x 1 = (forward 12 j i).eval₂ (Int.castRingHom E) x := by
  rw [hom,Finset.mul_sum,forward,Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have eq : (factor j i:E)*coeff j i k = rawA 12 j i k := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun a:ℤ => (a:E)) (factor_mul (j:=j) (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [one_pow,mul_one,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Int.coe_castRingHom,Polynomial.eval₂_pow,Polynomial.eval₂_X,← mul_assoc,eq]

theorem hom_backward (j i : ℕ) (x : E) :
    (factor j i:E)*hom j i 1 x = (backward 12 j i).eval₂ (Int.castRingHom E) x := by
  rw [hom,← Finset.sum_range_reflect,Finset.mul_sum,backward,Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have le : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  have eq : (factor j i:E)*coeff j i (i-k) = rawA 12 j i (i-k) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun a:ℤ => (a:E)) (factor_mul (j:=j) (Nat.sub_le i k))
  rw [Nat.add_sub_cancel,show i-(i-k)=k by omega]
  simp only [one_pow,mul_one,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Int.coe_castRingHom,Polynomial.eval₂_pow,Polynomial.eval₂_X,← mul_assoc,eq]

theorem hom_pair {j : ℕ} [CharZero E] (hj : 0 < j) (hn : j < 12)
    (i : ℕ) (x y : E) (hy : y ≠ 0) (hne : x ≠ y) :
    hom j i x y ≠ 0 ∨ hom j i y x ≠ 0 := by
  have m := no_common hj hn i (x/y) (fun e => hne ((div_eq_one_iff_eq hy).mp e))
  rw [← hom_forward,← hom_backward] at m
  have a := hom_scale j i (x/y) 1 y
  have b := hom_scale j i 1 (x/y) y
  rw [div_mul_cancel₀ _ hy,one_mul] at a b
  rw [a,b]
  exact m.imp (fun e => mul_ne_zero (right_ne_zero_of_mul e) (pow_ne_zero _ hy))
    (fun e => mul_ne_zero (right_ne_zero_of_mul e) (pow_ne_zero _ hy))

theorem hom_bound [NumberField E] (v : FinitePlace E) (j i : ℕ)
    {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (hom j i x y) ≤ 1 := by
  suffices h : ∀ s : Finset ℕ, v (∑ k ∈ s, (coeff j i k:E)*x^k*y^(i-k)) ≤ 1 from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s h ih =>
    rw [sum_insert h]
    refine (v.add_le _ _).trans (max_le ?_ ih)
    rw [map_mul,map_mul,map_pow,map_pow]
    have b := mul_le_mul (Place.integer v (coeff j i k)) (pow_le_one₀ (apply_nonneg v x) hx (n:=k))
      (pow_nonneg (apply_nonneg v x) _) (by norm_num)
    simpa only [one_mul] using mul_le_mul b (pow_le_one₀ (apply_nonneg v y) hy (n:=i-k))
      (pow_nonneg (apply_nonneg v y) _) (by norm_num)
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField Real
noncomputable section
variable {E : Type} [Field E] [NumberField E]

abbrev Arch (F : Type) [Field F] [NumberField F] := F →ₐ[ℚ] ℂ
abbrev PlaceSet (F : Type) [Field F] [NumberField F] := Finset (FinitePlace F)

def degree (F : Type) [Field F] [NumberField F] : ℝ := Module.finrank ℚ F
theorem degree_pos (F : Type) [Field F] [NumberField F] : 0 < degree F := by
  unfold degree; exact_mod_cast Module.finrank_pos

theorem card_arch : (Fintype.card (Arch E):ℝ) = degree E := by
  rw [degree,AlgHom.card]

def support (x : E) (hx : x ≠ 0) : PlaceSet E :=
  (FinitePlace.hasFiniteMulSupport hx).toFinset

theorem support_iff {x : E} {hx : x ≠ 0} {v : FinitePlace E} :
    v ∈ support x hx ↔ v x ≠ 1 := by
  exact Set.Finite.mem_toFinset (show (Function.mulSupport fun v : FinitePlace E => v x).Finite from FinitePlace.hasFiniteMulSupport hx)

theorem product_formula {x : E} (hx : x ≠ 0) (s : PlaceSet E) (hs : support x hx ⊆ s) :
    ∑ v ∈ s, -log (v x) = ∑ σ : Arch E, log ‖σ x‖ := by
  have h : Function.mulSupport (fun v : FinitePlace E => v x) ⊆ (s:Set (FinitePlace E)) :=
    fun v h => hs (support_iff.mpr h)
  have e := FinitePlace.prod_eq_inv_abs_norm hx
  rw [finprod_eq_prod_of_mulSupport_subset _ h] at e
  have z := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [Finset.sum_neg_distrib, ← Real.log_prod (f:=fun v : FinitePlace E => v x)
    (fun v _ => (FinitePlace.pos_iff.mpr hx).ne'),e,
    ← Real.log_prod (f:=fun σ : Arch E => ‖σ x‖)
      (fun σ _ => by simp [hx]), ← norm_prod,← z]
  simp [Rat.cast_abs,Real.log_inv]

theorem product_bound {x : E} (hx : x ≠ 0) (hi : ∀ v : FinitePlace E, v x ≤ 1)
    (s : PlaceSet E) :
    ∑ v ∈ s, -log (v x) ≤ ∑ σ : Arch E, log ‖σ x‖ := by
  classical
  rw [← product_formula hx (s ∪ support x hx) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro v _ _
  exact neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v x) (hi v))

theorem product_unit {x : E} (hx : x ≠ 0) (hi : ∀ v : FinitePlace E, v x = 1) :
    ∑ σ : Arch E, log ‖σ x‖ = 0 := by
  rw [← product_formula hx _ (Finset.Subset.refl _)]
  simp [hi]

def above (E : Type) [Field E] [NumberField E] (p : ℕ) : PlaceSet E :=
  if h : p=0 then ∅ else support (p:E) (by exact_mod_cast h)

def weight (v : FinitePlace E) (p : ℕ) := -log (v (p:E))

theorem above_iff {v : FinitePlace E} {p : ℕ} (hp : 0 < p) :
    v ∈ above E p ↔ v (p:E) < 1 := by
  rw [above,dite_eq_right hp.ne',support_iff]
  exact (Place.nat v p).lt_iff_ne.symm

theorem weight_pos {v : FinitePlace E} {p : ℕ} (hp : 0 < p) (h : v ∈ above E p) :
    0 < weight v p := neg_pos.mpr
    (Real.log_neg (FinitePlace.pos_iff.mpr (by exact_mod_cast hp.ne')) ((above_iff hp).mp h))

theorem sum_weights (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : 0 < p) :
    ∑ v ∈ above E p, weight v p = degree E * log p := by
  rw [above,dite_eq_right hp.ne']
  unfold weight
  rw [product_formula (by exact_mod_cast hp.ne' : (p:E) ≠ 0) _ (Finset.Subset.refl _)]
  simp only [map_natCast,Complex.norm_natCast,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,card_arch]

theorem unique_above {v : FinitePlace E} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : v ∈ above E p) (b : v ∈ above E q) : p=q := by
  by_contra ne
  have cop := (Nat.coprime_primes hp hq).mpr ne
  obtain ⟨x,y,h⟩ := cop.isCoprime
  have h' := congrArg (Int.castRingHom E) h
  simp only [map_add,map_mul,map_one,map_natCast,Int.coe_castRingHom] at h'
  have e := v.add_le ((x:E)*p) ((y:E)*q)
  rw [h',map_one,map_mul,map_mul] at e
  have x1 := mul_le_mul_of_nonneg_right (Place.integer v x) (apply_nonneg v (p:E))
  have y1 := mul_le_mul_of_nonneg_right (Place.integer v y) (apply_nonneg v (q:E))
  rw [one_mul] at x1 y1
  exact not_lt_of_ge e (max_lt (x1.trans_lt ((above_iff hp.pos).mp a))
    (y1.trans_lt ((above_iff hq.pos).mp b)))

end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField Real
noncomputable section
variable {E : Type} [Field E] [NumberField E] {t : Triple} {τ : Test}

theorem Test.num_bound (a : Test) (t : Triple) : |(a.num t:ℝ)| ≤ t.c := by
  cases a <;> simp only [num,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
  all_goals first | exact_mod_cast t.ca | exact_mod_cast t.cb

theorem Test.den_bound (a : Test) (t : Triple) : (a.den t:ℝ) ≤ t.c := by
  cases a <;> simp only [den]
  all_goals first | exact_mod_cast t.cb | exact le_rfl

namespace Cover
variable (e : Cover E t τ)

def diff (k : ℕ) := e.X-e.ζ^k*e.Y

theorem diff_ne (k : ℕ) : e.diff k ≠ 0 := by
  intro h
  have eq : e.X=e.ζ^k*e.Y := sub_eq_zero.mp h
  apply e.apart
  rw [eq,mul_pow,← pow_mul,mul_comm k, pow_mul,e.prim.pow_eq_one,one_pow,one_mul]

theorem diff_integral (k : ℕ) (v : FinitePlace E) : v (e.diff k) ≤ 1 := by
  apply le_trans (Place.sub v _ _)
  rw [map_mul,map_pow,Place.root v e.prim,one_pow,one_mul]
  exact max_le (e.integral v).1 (e.integral v).2

theorem arch_bound (σ : Arch E) :
    ‖σ e.X‖^12 ≤ 4*(t.c:ℝ) ∧ ‖σ e.Y‖^12 ≤ 4*(t.c:ℝ) := by
  have l := τ.num_bound t
  have h := τ.den_bound t
  by_cases hd : τ.dihedral
  · have a : ‖σ e.u‖^2 ≤ (t.c:ℝ) := by
      rw [← norm_pow,← map_pow,e.u_sq hd,map_intCast,Complex.norm_intCast]
      exact l
    have b : ‖σ e.r‖^2 ≤ (t.c:ℝ) := by
      rw [← norm_pow,← map_pow,e.r_sq hd,map_natCast,Complex.norm_natCast]
      exact h
    have g : (‖σ e.r‖+‖σ e.u‖)^2 ≤ 4*(t.c:ℝ) := by
      linarith [sq_nonneg (‖σ e.r‖-‖σ e.u‖)]
    constructor
    · rw [show (12:ℕ) = 6*2 by decide,pow_mul,← norm_pow,← map_pow,← e.plus,map_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans g
    · rw [show (12:ℕ) = 6*2 by decide,pow_mul,← norm_pow,← map_pow,← e.minus,map_sub]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans g
  · obtain ⟨a,b⟩ := e.cyclicEq hd
    rw [← norm_pow,← norm_pow,← map_pow,← map_pow,a,b,map_intCast,map_natCast,
      Complex.norm_intCast,Complex.norm_natCast]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) t.c]

theorem arch_diff (k : ℕ) (σ : Arch E) :
    log ‖σ (e.diff k)‖ ≤ log t.c/12+(1+2/12)*log 2 := by
  have z : IsPrimitiveRoot (σ e.ζ) 12 := e.prim.map_of_injective σ.injective
  have bound : ‖σ (e.diff k)‖^12 ≤ (2:ℝ)^14*t.c := by
    obtain ⟨a,b⟩ := e.arch_bound σ
    have h : ‖σ (e.diff k)‖ ≤ ‖σ e.X‖ + ‖σ e.Y‖ := by
      rw [diff,map_sub,map_mul,map_pow]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_pow,z.norm'_eq_one (by decide),one_pow,one_mul]
    have A : ‖σ (e.diff k)‖ ≤ 2*max ‖σ e.X‖ ‖σ e.Y‖ := by
      linarith [le_max_left ‖σ e.X‖ ‖σ e.Y‖,le_max_right ‖σ e.X‖ ‖σ e.Y‖]
    refine (pow_le_pow_left₀ (norm_nonneg _) A _).trans ?_
    rw [mul_pow]
    rcases le_total ‖σ e.X‖ ‖σ e.Y‖ with c|c
    · rw [max_eq_right c]; linarith
    · rw [max_eq_left c]; linarith
  have hn := e.diff_ne k
  have n : 0 < ‖σ (e.diff k)‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn)
  have h := log_le_log (by positivity) bound
  rw [log_pow,log_mul (by positivity) (by exact_mod_cast t.hc.ne'),log_pow] at h
  push_cast at h;linarith

theorem wedge_sum (k : ℕ) (w : PlaceSet E) :
    ∑ v ∈ w, -log (v (e.diff k)) ≤ degree E * (log t.c/12+(1+2/12)*log 2) := by
  refine (product_bound (e.diff_ne k) (e.diff_integral k) w).trans ?_
  refine (Finset.sum_le_sum (fun σ _ => e.arch_diff k σ)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_arch]

theorem wedge_primes (k : ℕ) (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, ∑ v ∈ above E p, -log (v (e.diff k)) ≤
       degree E * (log t.c/12+(1+2/12)*log 2) := by
  classical
  have d : (s:Set ℕ).PairwiseDisjoint (above E) := by
    intro p h q h' ne
    apply Finset.disjoint_left.mpr
    intro v a b
    exact ne (unique_above (hp p h) (hp q h') a b)
  rw [← Finset.sum_biUnion d]
  exact e.wedge_sum _ _

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open Real NumberField

def smallPrimes : Finset ℕ := {2,3}
def penalty (p : ℕ) : ℚ := if p ∈ smallPrimes then (if p=2 then 4 else 2) else 0

def pool (t : Triple) : Finset ℕ :=
  t.a.primeFactors ∪ t.b.primeFactors ∪ t.c.primeFactors ∪ smallPrimes

theorem prime_pool {p : ℕ} {t : Triple} (hp : p ∈ pool t) : p.Prime := by
  simp only [pool,Finset.mem_union] at hp
  rcases hp with ((h|h)|h)|h
  · exact (Nat.mem_primeFactors.mp h).1
  · exact (Nat.mem_primeFactors.mp h).1
  · exact (Nat.mem_primeFactors.mp h).1
  · simp only [smallPrimes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> decide

theorem included {s : Finset ℕ} {t : Triple} (h : pool t ⊆ s) :
    t.a.primeFactors ⊆ s ∧ t.b.primeFactors ⊆ s ∧ t.c.primeFactors ⊆ s ∧ smallPrimes ⊆ s := by
  unfold pool at h
  simpa only [Finset.union_subset_iff,and_assoc] using h

theorem log_from_bits (x : ℕ) : bits x * log 2 = log x :=
  div_mul_cancel₀ _ ln2.ne'

theorem log_expand {x : ℕ} {s : Finset ℕ} (hx : 0 < x) (h : x.primeFactors ⊆ s) :
    ∑ p ∈ s, (x.factorization p:ℝ)*log p = log x := by
  rw [← log_from_bits x,bits_factor hx,Finset.sum_mul]
  symm
  simp only [mul_assoc, log_from_bits]
  apply Finset.sum_subset h
  intro p _ hp
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hp
  rw [hp,Nat.cast_zero,zero_mul]

theorem total_penalty {s : Finset ℕ} (h : smallPrimes ⊆ s) :
    ∑ p ∈ s, (penalty p:ℝ)*log p = 2*log 12 := by
  have split : log 12 = log 2 + log 2 + log 3 := by
    rw [show (12:ℝ) = 2*2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)]
  rw [← Finset.sum_subset h]
  · norm_num [smallPrimes,penalty]
    linarith
  · intro p _ hp; simp [penalty,hp]

def Leg.weight : Leg → ℚ
 | .act => 1
 | .doubleAct => 1/2
 | _ => 0

theorem Leg.ref_eq (l : Leg) (P : Profile) :
    l.refSlope P = l.weight*P.mu := by cases l <;> norm_num [refSlope,weight]; ring

namespace Test
def ideal (τ : Test) (t : Triple) (p : ℕ) : ℚ :=
  τ.left.weight*t.a.factorization p + τ.right.weight*t.b.factorization p +
    τ.sum.weight*t.c.factorization p

noncomputable def measuredHeight (τ : Test) (t : Triple) : ℝ :=
  τ.left.weight*log t.a + τ.right.weight*log t.b + τ.sum.weight*log t.c

theorem log_identity {s : Finset ℕ} {t : Triple} (τ : Test) (hs : pool t ⊆ s) :
    ∑ p ∈ s, (τ.ideal t p:ℝ)*log p = τ.measuredHeight t := by
  obtain ⟨ha,hb,hc,_⟩ := included hs
  unfold ideal measuredHeight
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum,log_expand t.ha ha,log_expand t.hb hb,log_expand t.hc hc]

theorem first_loss {t : Triple} {i : ℕ} (hi : 5 ≤ i) (hu : i < 40) (h : cell t i) :
    t.c ≤ 2^24*t.a := by
  have e : ∀ u : Fin 40, 5 ≤ u.val → 2^136 ≤ edge u.val := by decide +kernel
  have hx := Nat.mul_le_mul_right t.c (e ⟨i,hu⟩ hi)
  have hl : edge i*t.c ≤ 2^160*t.a := h.1
  change 2^136*t.c ≤ edge i*t.c at hx
  omega

end Test

structure Budget (t : Triple) (τ : Test) where
  q : ℕ → ℚ
  nonneg : ∀ p, 0 ≤ q p
  loss : ∀ p, p.Prime → τ.ideal t p - penalty p ≤ q p

namespace Budget
variable {t : Triple} {τ : Test}
noncomputable def mass (b : Budget t τ) (s : Finset ℕ) :=
  ∑ p ∈ s, (b.q p:ℝ) * log p / 6

theorem total (b : Budget t τ) {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) (hs : pool t ⊆ s) :
    2 * (τ.measuredHeight t - 2*log 12) / 12 ≤ b.mass s := by
  unfold mass
  rw [← Finset.sum_div,← τ.log_identity hs,← total_penalty (included hs).2.2.2,
      ← Finset.sum_sub_distrib]
  have h : ∑ p ∈ s, ((τ.ideal t p:ℝ)*log p - (penalty p:ℝ)*log p) ≤
      ∑ p ∈ s, (b.q p:ℝ)*log p := by
    apply Finset.sum_le_sum
    intro p hx
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.loss p (hp p hx))
      (log_nonneg (by exact_mod_cast (hp p hx).one_lt.le))
  linarith
end Budget

end ABC3.Twelve

namespace ABC3.Twelve
open Real NumberField
noncomputable section
open scoped Classical

/-- Per-place lines and weights in the units of the normalized valuation v(p)=1. -/
structure Flags (E : Type) [Field E] [NumberField E] where
  vec : ℕ → FinitePlace E → E × E
  w : ℕ → FinitePlace E → ℚ

namespace Flags
variable {E : Type} [Field E] [NumberField E]
def total (f : Flags E) (s : Finset ℕ) :=
  (∑ p ∈ s, ∑ v ∈ above E p, weight v p * f.w p v) / degree E

def atLine (f : Flags E) (s : Finset ℕ) (l : E × E) :=
  (∑ p ∈ s, ∑ v ∈ above E p,
   if wedge l (f.vec p v) = 0 then weight v p * f.w p v else 0) / degree E

/-- Sufficient stability criterion that charges every marked piece to the
line under consideration. -/
def robust (f : Flags E) (s : Finset ℕ) (M : ℝ) : Prop :=
  ∀ l : E × E, l ≠ 0 → 2 * (f.atLine s l + M) ≤ f.total s + M
end Flags

variable {E : Type} [Field E] [NumberField E] {t : Triple} {τ : Test}

omit [NumberField E] in
theorem wedge_trans {x y l : E × E} (h : l ≠ 0) (a : wedge l x = 0)
    (b : wedge l y = 0) : wedge x y = 0 := by
  unfold wedge at *
  by_cases e : l.1 = 0
  · have ne : l.2 ≠ 0 := fun r => h (Prod.ext e r)
    apply (mul_eq_zero.mp (show l.2*(x.1*y.2-x.2*y.1) = 0 by
      linear_combination x.2*b - y.2*a)).resolve_left ne
  exact (mul_eq_zero.mp (show l.1*(x.1*y.2-x.2*y.1) = 0 by
    linear_combination x.1*b - y.1*a)).resolve_left e

namespace Cover
variable (e : Cover E t τ)
omit [NumberField E] in
theorem common_diff {l : E × E} (hl : l ≠ 0) {k m : ℕ} (a : wedge l (e.flag k)=0)
    (b : wedge l (e.flag m)=0) : e.diff k = e.diff m := by
  have h := wedge_trans hl a b
  rw [flag,flag,ray,ray,twist_wedge] at h
  have q := (mul_eq_zero.mp h).resolve_left (det_ne e.prim)
  change e.ζ^k*1-1*e.ζ^m=0 at q
  rw [mul_one,one_mul,sub_eq_zero] at q
  rw [diff,diff,q]

def arrange (e : Cover E t τ) (b : Budget t τ) (idx : ℕ → FinitePlace E → ℕ) :
    Flags E where
  vec p v := e.flag (idx p v)
  w p _ := b.q p / 6

theorem arrange_total (b : Budget t τ) (idx : ℕ → FinitePlace E → ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (e.arrange b idx).total s = b.mass s := by
  rw [Flags.total,div_eq_iff (degree_pos E).ne',Budget.mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p h
  change ∑ v ∈ above E p, weight v p * ((↑(b.q p / 6:ℚ)):ℝ) = _
  rw [← Finset.sum_mul,sum_weights E (hs p h).pos]
  push_cast;ring

def Close (e : Cover E t τ) (b : Budget t τ) (idx : ℕ → FinitePlace E → ℕ)
    (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ∀ v ∈ above E p, weight v p * b.q p ≤ -log (v (e.diff (idx p v)))

theorem arrange_line (b : Budget t τ) (idx : ℕ → FinitePlace E → ℕ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : e.Close b idx s)
    {l : E × E} (hl : l ≠ 0) : (e.arrange b idx).atLine s l ≤
      2/12 * (log t.c/12+(1+2/12)*log 2) := by
  obtain ⟨k,hk⟩ : ∃ k, ∀ n, wedge l (e.flag n) = 0 → e.diff n = e.diff k := by
    by_cases a : ∃ k, wedge l (e.flag k) = 0
    · obtain ⟨k,hk⟩ := a
      exact ⟨k,fun n h => e.common_diff hl h hk⟩
    exact ⟨0,fun n h => (a ⟨n,h⟩).elim⟩
  rw [Flags.atLine,div_le_iff₀ (degree_pos E)]
  have w := e.wedge_primes k s hs
  refine le_trans ?_ (show
    (∑ p ∈ s, ∑ v ∈ above E p, (-log (v (e.diff k))) / 6) ≤ _ from ?_)
  · apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro v hv
    split
    next hv' =>
      change weight v p * (↑(b.q p/6:ℚ):ℝ) ≤ _
      have g := h p hp v hv
      rw [hk (idx p v) hv'] at g
      push_cast; linarith only [g]
    next =>
      have a := Real.log_nonpos (apply_nonneg _ _) (e.diff_integral k v)
      linarith
  · simp only [← Finset.sum_div]
    linarith only [w]

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open scoped ComplexConjugate
open NumberField Real
noncomputable section

def rowMap {E F : Type} [Field E] [Field F] (φ : E →+* F) (w : E × E) : F × F :=
  (φ w.1,φ w.2)

theorem map_twist {E F : Type} [Field E] [Field F] (φ : E →+* F) (z : E) (w : E × E) :
    rowMap φ (twist z w) = twist (φ z) (rowMap φ w) := by
  simp [rowMap,twist]

def realLine {E : Type} [Field E] [NumberField E] (w : E × E) :=
  ∀ σ : Arch E, wedge (rowMap σ.toRingHom w)
      (rowMap (starRingEnd ℂ) (rowMap σ.toRingHom w)) = 0

theorem real_of_twist {z x y : ℂ} (h : conj z=z⁻¹) (e : ‖x‖ = ‖y‖) :
    wedge (twist z (x,y)) (rowMap (starRingEnd ℂ) (twist z (x,y)))=0 := by
  have eq : x*conj x = y*conj y := by rw [Complex.mul_conj',Complex.mul_conj',e]
  rw [map_twist,h,show twist z⁻¹ (rowMap (starRingEnd ℂ) (x,y)) = twist z (conj y,conj x) by
    simp [twist,rowMap,add_comm],twist_wedge]
  simp only [wedge,eq,sub_self,mul_zero]

theorem conj_pos_sqrt {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^2=n) : conj z=z := by
  have hz : z ≠ 0 := fun e => (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0)
    (by rw [← h,e];simp)
  have norm : ‖z‖^2=n := by rw [← norm_pow,h,Complex.norm_natCast]
  apply mul_left_cancel₀ hz
  rw [Complex.mul_conj',← Complex.ofReal_pow,norm,Complex.ofReal_natCast,← h,pow_two]

theorem conj_neg_sqrt {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^2=-(n:ℂ)) : conj z= -z := by
  have hz : z ≠ 0 := by
    intro e
    rw [e] at h
    simp [hn.ne'] at h
  have norm : ‖z‖^2=n := by rw [← norm_pow,h,norm_neg,Complex.norm_natCast]
  apply mul_left_cancel₀ hz
  rw [Complex.mul_conj',← Complex.ofReal_pow,norm,Complex.ofReal_natCast,mul_neg,← pow_two,h,neg_neg]

namespace Cover
variable {E : Type} [Field E] {t : Triple} {τ : Test} (e : Cover E t τ)
def coords (j i : ℕ) : E × E :=
  (e.X^j*hom j i (e.X^12) (e.Y^12),e.Y^j*hom j i (e.Y^12) (e.X^12))
def mark (j i : ℕ) : E × E := twist (e.ζ^j) (e.coords j i)

theorem primary (j : ℕ) : e.coords j 0 = (e.X^j,e.Y^j) := by
  have h : coeff j 0 0 = 1 := by simp [coeff,factor,Interpolation.rawA,Interpolation.side]
  simp [coords,hom,h]

theorem primitive_of_index {j : ℕ} (h : j ∈ ([1,5] : List ℕ)) :
    IsPrimitiveRoot (e.ζ^j) 12 := by
  apply e.prim.pow_of_coprime
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide

theorem mark_ne [CharZero E] {j : ℕ} (h : j ∈ ([1,5] : List ℕ)) (i : ℕ) :
    e.mark j i ≠ 0 := by
  apply twist_nonzero (det_ne (e.primitive_of_index h))
  obtain ⟨x,y⟩ := e.nonzero
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have h1 : 0 < j := by omega
  have h2 : j < 12 := by omega
  intro z
  rcases hom_pair h1 h2 i (e.X^12) (e.Y^12) (pow_ne_zero _ y) e.apart with a|a
  · exact mul_ne_zero (pow_ne_zero j x) a (congrArg Prod.fst z)
  · exact mul_ne_zero (pow_ne_zero j y) a (congrArg Prod.snd z)

theorem coords_map {K : Type} [Field K] (σ : E →+* K) (j i : ℕ) :
    rowMap σ (e.coords j i) = (e.map σ).coords j i := by
  simp [coords,rowMap,map,hom_map]

variable [NumberField E]

theorem coords_integral (v : FinitePlace E) (j i : ℕ) :
    v (e.coords j i).1 ≤ 1 ∧ v (e.coords j i).2 ≤ 1 := by
  have m (x y : E) (a : v x ≤ 1) (b : v y ≤ 1) :
      v (x^j*hom j i (x^12) (y^12)) ≤ 1 := by
    have h := hom_bound v j i (x:=x^12) (y:=y^12)
      (by rw [map_pow];exact pow_le_one₀ (apply_nonneg _ _) a)
      (by rw [map_pow];exact pow_le_one₀ (apply_nonneg _ _) b)
    rw [map_mul,map_pow]
    exact (mul_le_mul (pow_le_one₀ (apply_nonneg _ _) a) h (apply_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  exact ⟨m _ _ (e.integral v).1 (e.integral v).2,m _ _ (e.integral v).2 (e.integral v).1⟩

theorem circle_eq (h : τ.realCircle) (σ : Arch E) :
    conj (σ e.X^6) = σ e.Y^6 ∧ ‖σ e.X‖ = ‖σ e.Y‖ := by
  have u : τ = Test.D := by cases τ <;> simp_all only [Test.realCircle,Bool.false_eq_true]
  subst τ
  have r : (σ e.r)^2=t.b := by rw [← map_pow,e.r_sq (by rfl),map_natCast]; rfl
  have v : (σ e.u)^2=-(t.a:ℂ) := by
    rw [← map_pow,e.u_sq (by rfl),map_intCast,Test.num,Int.cast_neg,Int.cast_natCast]
  have eq : conj (σ e.X^6) = σ e.Y^6 := by
    rw [← map_pow,← map_pow,← e.plus,← e.minus,map_add,map_sub,map_add,
      conj_pos_sqrt t.hb r,conj_neg_sqrt t.ha v,sub_eq_add_neg]
  refine ⟨eq,?_⟩
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (6:ℕ)≠0)).mp
  rw [← norm_pow,← norm_pow,← eq]
  simp

theorem real_mark (h : τ.realCircle) (j i : ℕ) : realLine (e.mark j i) := by
  intro σ
  rw [mark,map_twist,coords_map]
  have hz : IsPrimitiveRoot (σ e.ζ) 12 := e.prim.map_of_injective σ.injective
  have hc : conj (σ.toRingHom (e.ζ^j)) = (σ.toRingHom (e.ζ^j))⁻¹ := by
    change conj (σ (e.ζ ^ j)) = (σ (e.ζ ^ j))⁻¹
    rw [map_pow,map_pow,conj_root hz,inv_pow]
  obtain ⟨he,hn⟩ := e.circle_eq h σ
  have hX : conj (σ e.X ^ 12) = σ e.Y ^ 12 := by
    rw [show 12=6*2 by decide,pow_mul,pow_mul,map_pow,he]
  have hY : conj (σ e.Y ^ 12) = σ e.X ^ 12 := by rw [← hX];simp
  have hm := hom_map (starRingEnd ℂ) j i (σ e.X^12) (σ e.Y^12)
  rw [hX,hY] at hm
  apply real_of_twist hc
  simp only [map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,norm_mul,norm_pow,hn]
  rw [← hm]
  simp

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField Real
open scoped ComplexConjugate
noncomputable section

variable {E : Type} [Field E]

def untwist (z : E) (w : E × E) : E × E :=
  ((w.1*z⁻¹-w.2)/det z,(w.2-w.1*z)/det z)

theorem untwist_twist {z : E} (hz : det z ≠ 0) (w : E × E) :
    untwist z (twist z w) = w := by
  ext <;> simp only [untwist,twist] <;> rw [div_eq_iff hz] <;> unfold det <;> ring

theorem twist_inv (z : E) (w : E × E) : twist z⁻¹ w = twist z w.swap := by
  simp only [twist,Prod.fst_swap,Prod.snd_swap,inv_inv]
  congr 1 <;> exact add_comm _ _

theorem untwist_inv (z : E) (w : E × E) : untwist z⁻¹ w = (untwist z w).swap := by
  simp only [untwist,det,inv_inv]
  congr 1
  · nth_rw 1 [← neg_sub (w.2) (w.1*z), ← neg_sub z⁻¹ z];rw [neg_div_neg_eq]
  · nth_rw 1 [← neg_sub (w.1*z⁻¹) w.2, ← neg_sub z⁻¹ z];rw [neg_div_neg_eq]

variable [NumberField E]

def localArch (σ : Arch E) (w : E × E) : ℝ :=
  log (‖σ w.1‖^2 + ‖σ w.2‖^2) / 2

theorem localArch_swap (σ : Arch E) (w : E × E) : localArch σ w.swap = localArch σ w := by
  simp only [localArch,Prod.fst_swap,Prod.snd_swap,add_comm]

def metricLog (z : E) (σ : Arch E) (w : E × E) : ℝ :=
  log ‖σ (det z)‖ / 2 + localArch σ (untwist z w)

def archHeight (z : E) (w : E × E) : ℝ :=
  (∑ σ : Arch E, metricLog z σ w) / degree E

def metricCompatible (z : E) := ∀ σ : Arch E, conj (σ z) = (σ z)⁻¹

theorem comp_real {z : E} (σ : Arch E) (w : E × E) :
    metricLog z ((ComplexEmbedding.conjugate σ.toRingHom).toRatAlgHom) w = metricLog z σ w := by
  have he (u : E) : ‖((ComplexEmbedding.conjugate σ.toRingHom).toRatAlgHom) u‖ = ‖σ u‖ :=
    show ‖conj (σ u)‖ = _ from Complex.norm_conj _
  simp only [metricLog,localArch,he]

theorem arch_twist {z : E} (hz : IsPrimitiveRoot z 12) (w : E × E) :
    archHeight z (twist z w) = (∑ σ : Arch E, localArch σ w) / degree E := by
  simp only [archHeight,metricLog,untwist_twist (det_ne hz),Finset.sum_add_distrib,
    ← Finset.sum_div, product_unit (det_ne hz) (fun v => Place.det_norm v hz), zero_div, zero_add]

theorem arch_inv {z : E} (hz : IsPrimitiveRoot z 12) (w : E × E) :
    archHeight z (twist z⁻¹ w) = (∑ σ : Arch E, localArch σ w) / degree E := by
  simp only [twist_inv,arch_twist hz,localArch_swap]

def pull (g : E ≃ₐ[ℚ] E) (w : E × E) := rowMap g.symm.toRingEquiv.toRingHom w

theorem localArch_pull (σ : Arch E) (g : E ≃ₐ[ℚ] E) (w : E × E) :
    localArch σ (pull g w) = localArch (σ.comp g.symm.toAlgHom) w := rfl

theorem arch_pull {z y : E} (hz : IsPrimitiveRoot z 12)
    (g : E ≃ₐ[ℚ] E) (hy : g z=y ∨ g z=y⁻¹) (w : E × E) :
    archHeight z (pull g (twist y w)) = (∑ σ : Arch E, localArch σ w) / degree E := by
  have r : (∑ σ : Arch E, localArch σ (pull g w)) = ∑ σ : Arch E, localArch σ w := by
    let e : Arch E ≃ Arch E := {
      toFun := fun σ => σ.comp g.symm.toAlgHom
      invFun := fun σ => σ.comp g.toAlgHom
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [pull,map_twist]
  change archHeight z (twist (g.symm y) (pull g w)) = _
  rcases hy with h|h
  · rw [show g.symm y=z by rw [←h,AlgEquiv.symm_apply_apply],arch_twist hz,r]
  · have e : g.symm y=z⁻¹ := by
      apply g.injective
      rw [AlgEquiv.apply_symm_apply,map_inv₀,h,inv_inv]
    rw [e,arch_inv hz,r]

namespace Cover
variable {t : Triple} {τ : Test} (e : Cover E t τ)

theorem compatible : metricCompatible e.ζ := by
  intro σ
  exact conj_root (e.prim.map_of_injective σ.injective)

theorem flag_arch (k : ℕ) : archHeight e.ζ (e.flag k) = log 2/2 := by
  rw [flag,ray,arch_twist e.prim]
  have h (σ : Arch E) : localArch σ (e.ζ^k,1) = log 2/2 := by
    have hz : IsPrimitiveRoot (σ e.ζ) 12 := e.prim.map_of_injective σ.injective
    rw [localArch]
    simp only [map_one,norm_one,map_pow,norm_pow,hz.norm'_eq_one (by decide),one_pow]
    norm_num
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_arch]
  rw [mul_div_cancel_left₀ _ (degree_pos E).ne']

variable [IsGalois ℚ E]
theorem mark_arch (k : Fin 2) (i : ℕ) (g : E ≃ₐ[ℚ] E)
    (hg : g.toAlgHom.comp e.F.val = e.emb k) :
    archHeight e.ζ (pull g (e.mark (rep k) i)) =
      (∑ σ : Arch E, localArch σ (e.coords (rep k) i)) / degree E := by
  have h := congrArg (fun p : e.F →ₐ[ℚ] E => p e.gen) hg
  change g (e.ζ+e.ζ⁻¹) = e.emb k e.gen at h
  rw [map_add,map_inv₀,e.emb_spec] at h
  have ne := e.prim.ne_zero (by decide)
  have gn : g e.ζ ≠ 0 := (map_ne_zero_iff g g.injective).mpr ne
  apply arch_pull e.prim
  exact ((trace_eq gn (pow_ne_zero _ ne)).mp h).imp_right eq_inv_of_mul_eq_one_left

end Cover
end
end ABC3.Twelve

