import ABC3.TwelveScalar
import ABC3.TwelvePlacement
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}


def charge (w : ℚ) : ℝ := 2*(↑(w/6:ℚ):ℝ)*(Real.log 2/2)

namespace Cover
variable {t : Triple} {τ : Test} (e : Cover E t τ)

def height (j i : ℕ) := (∑ σ : Arch E, localArch σ (e.coords j i)) / degree E

def marks : H.Marks E where
  metric := e.ζ
  circle := τ.realCircle
  row := e.mark
  height := e.height

theorem mark_integral {j : ℕ} (hj : j∈names) (i : ℕ) :
    H.integralPair (e.mark j i) := by
  intro w
  obtain ⟨a,b⟩ := e.coords_integral w j i
  apply max_le_iff.mp
  exact le_trans (Place.twisted_size w (e.primitive_of_index hj) (e.coords j i).1
    (e.coords j i).2).le (max_le a b)

variable [IsGalois ℚ E]
theorem marks_good : e.marks.good e.fields τ.shape.bands := by
  refine ⟨det_ne e.prim,e.compatible,?_⟩
  intro d hd
  have hj := τ.shape.strip_name d hd
  refine ⟨e.mark_ne hj _,e.mark_integral hj _,fun h => e.real_mark h _ _,?_⟩
  intro g hg
  have h := hg.trans (e.label_restrict (d.label false))
  have q := e.mark_arch (position d.j) d.i g h
  rw [rep_position hj] at q
  exact q.le

def eligible (W : Completion e.fields p v) (b : Budget t τ) (A : ℝ) (k : ℕ) :=
  W.V.At (b.q p) (e.diff k) ∧ ∃ B : H.BasisRows E,
    B.good e.fields e.marks τ.shape.bands (e.flag k) (b.q p/6) ∧
      H.pays W (e.localPi p) τ.shape.bands B (b.q p/6) A

theorem net_local {b : Budget t τ} {idx : ℕ → FinitePlace E → ℕ}
    (W : Completion e.fields p v) {A : ℝ}
    (h : e.eligible W b A (idx p v)) :
    H.localTest W τ.shape.bands e.marks (e.arrange b idx)
      (A-τ.shape.localFee p-charge (b.q p)) := by
  obtain ⟨_,B,hB,g⟩ := h
  refine ⟨separate_signs W,_,uniform W,B,hB,A,g,?_⟩
  rw [← fee_eq W]
  change _ ≤ _ - 2* (↑(b.q p/6:ℚ):ℝ)*archHeight e.ζ (e.flag (idx p v))
  rw [e.flag_arch,charge]
  linarith

theorem local_close {b : Budget t τ} (W : Completion e.fields p v) {k : ℕ} {A : ℝ}
    (h : e.eligible W b A k) (hv : v ∈ above E p) :
    weight v p * b.q p ≤ -Real.log (v (e.diff k)) := by
  obtain ⟨s,a⟩ := W.V.exists_val (e.diff_ne k)
  rw [W.induces _ _ a]
  exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (h.1.le a)) (weight_pos W.V.pos hv).le

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} (e : Cover E t τ)

def net (b : Budget t τ) (A : ℕ → ℝ) (p : ℕ) :=
  A p-τ.shape.localFee p-charge (b.q p)

def ceiling (e : Cover E t τ) :=
  e.marks.cost τ.shape.bands + H.infinity τ.shape.bands τ.realCircle

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open Real
noncomputable section

def Demand.coefficient (B : Profile) (p : ℕ) : Demand → ℝ
 | .extra => 0
 | .occurs l m => (baseCol B l).get p m

def Demand.reference : Demand → ℚ
 | .extra => 0
 | .occurs l m => l.weight*m

def contribution (c : Column) (x p : ℕ) : ℝ :=
  if p∈x.primeFactors then c.get p (x.factorization p) else 0

theorem contribution_log (c : Column) {x : ℕ} {S : Finset ℕ}
    (h : x.primeFactors ⊆ S) :
    ∑ p∈S, log p * contribution c x p = c.cost 0 x * log 2 := by
  rw [← Finset.sum_subset h (f:=fun p : ℕ => log p * contribution c x p)
      (fun p _ hp => by simp [contribution,hp]),Column.cost,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [contribution,ite_eq_left hp,Nat.cast_zero,sub_zero,mul_assoc,log_from_bits,mul_comm]

namespace Test
variable (τ : Test) (t : Triple)

theorem reference (p : ℕ) : (τ.demand t p).reference=τ.ideal t p := by
  unfold demand ideal
  split
  next h =>
    simp [Demand.reference,mult_zero (separate t.cop h),mult_zero (separate t.ac h)]
  next a =>
    split
    next h =>
      simp [Demand.reference,mult_zero a,mult_zero (separate t.bc h)]
    next b =>
      split
      next h => simp [Demand.reference,mult_zero a,mult_zero b]
      next c => simp [Demand.reference,mult_zero a,mult_zero b,mult_zero c]

theorem coefficient (p : ℕ) :
    (τ.demand t p).coefficient τ.shape p =
      contribution τ.src.a t.a p + contribution τ.src.b t.b p + contribution τ.src.c t.c p := by
  rw [demand,τ.left_eq,τ.right_eq,τ.sum_eq]
  split
  next h => simp [Demand.coefficient,contribution,h,separate t.cop h,separate t.ac h]
  next a =>
    split
    next h => simp [Demand.coefficient,contribution,a,h,separate t.bc h]
    next b =>
      split
      next h => simp [Demand.coefficient,contribution,a,b,h]
      next h => simp [Demand.coefficient,contribution,a,b,h]

theorem bill_log {S : Finset ℕ} (hs : pool t ⊆ S) :
    ∑ p∈S, log p * (τ.demand t p).coefficient τ.shape p = τ.src.bill t * log 2 := by
  obtain ⟨a,b,c,_⟩ := included hs
  simp only [τ.coefficient,mul_add,Finset.sum_add_distrib,contribution_log _ a,contribution_log _ b,
    contribution_log _ c,Source.bill,add_mul]

end Test

def Demand.amount (B : Profile) (p : ℕ) (g : Demand) :=
  B.mu*g.reference + g.coefficient B p/1000000

def localTarget (B : Profile) (g : Demand) (p : ℕ) (q : ℚ) (bonus : ℝ) :=
  g.amount B p + bonus + charge q

def target {t : Triple} {τ : Test} (b : Budget t τ) (bonus : ℕ → ℝ) (p : ℕ) :=
  localTarget τ.shape (τ.demand t p) p (b.q p) (bonus p)

def expenses (B : Profile) (S : Finset ℕ) (bonus : ℕ → ℝ) :=
  ∑ p∈S, log p * (B.localFee p - bonus p)

variable {t : Triple} {τ : Test}
theorem account (b : Budget t τ) (bonus : ℕ → ℝ) {S : Finset ℕ} (hs : pool t ⊆ S) :
    ∑ p ∈ S, log p * Cover.net b (target b bonus) p =
      τ.shape.mu*τ.measuredHeight t + τ.src.bill t*log 2/1000000 -
      expenses τ.shape S bonus := by
  rw [← τ.log_identity hs,← τ.bill_log t hs,Finset.mul_sum,Finset.sum_div,expenses,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Cover.net,target,localTarget,Demand.amount,τ.reference]
  ring

end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  (W : Completion e.fields p v)

theorem integral_at (hv : v∈above E p) (k : ℕ) : W.V.At 0 (e.diff k) := by
  obtain ⟨r,h⟩ := W.V.exists_val (e.diff_ne k)
  have g := Real.log_nonpos (apply_nonneg v _) (e.diff_integral k v)
  have a : 0 ≤ (r:ℝ) := nonneg_of_mul_nonneg_right
    ((W.induces _ _ h) ▸ (show 0≤ -Real.log (v (e.diff k)) by linarith)) (weight_pos W.V.pos hv)
  rw [PrimeVal.At,h,WithTop.coe_le_coe]
  exact_mod_cast a

theorem close_flag (hv : v∈above E p) {g : Region} {k : ℕ} {q : ℚ}
    (hq : q ≤ g.depth) (h : SectionAt W.V e.F.toSubfield e.X e.Y g (e.ζ^k)) :
    W.V.At q (e.diff k) := by
  obtain ⟨a,b,c⟩ := h
  cases g with
  | shifted s u x y clip =>
    change W.V.ν e.Y=((0:ℚ):WithTop ℚ) at b
    have h₁ : W.V.ν (e.X/e.Y/e.ζ^k-1)=u := c.2.1
    rw [W.V.ratio_depth (W.V.z_unit e.prim k)] at h₁
    have d : e.diff k=(e.X/e.Y-e.ζ^k)*e.Y := by
      rw [diff,sub_mul,div_mul_cancel₀ _ (W.V.nz b)]
    have l := W.V.mul h₁ b
    rw [← d,add_zero] at l
    exact (show W.V.At u (e.diff k) from l.ge).weaken hq
  | _ => exact (integral_at W hv k).weaken hq

def supplies (e : Cover E t τ) (W : Completion e.fields p v)
    (q : ℚ) (A : ℝ) (w : E) : Prop :=
  ∃ B : H.BasisRows E, B.good e.fields e.marks τ.shape.bands (ray e.ζ w) (q/6) ∧
    H.pays W (e.localPi p) τ.shape.bands B (q/6) A

end Cover

def Demand.valid (g : Demand) := match g with
 | .occurs _ m => 0<m
 | .extra => True

def Demand.localBounds (P : Profile) (p : ℕ) (g : Demand) (bonus : ℝ) (q : ℚ) :=
  0≤q ∧ g.reference-penalty p ≤ q ∧ (g=.extra → q=0) ∧
    ∀ r : Region, g.allows p r → q ≤ r.depth ∧
    ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : Triple} {τ : Test}
      (e : Cover E t τ), τ.shape=P →
    ∀ {v : FinitePlace E} (W : Completion e.fields p v), ∀ w : E,
      (SectionAt W.V e.F.toSubfield e.X e.Y r w ∨
        (r.isPole ∧ w=1 ∧ SectionAt W.V e.F.toSubfield e.Y e.X r 1)) →
      e.supplies W q (localTarget P g p q bonus) w

def LocalBounds (P : Profile) (bonus : ℕ → ℝ) :=
  ∀ p, p.Prime → ∀ g : Demand, g.valid → ∃ q, g.localBounds P p (bonus p) q

variable {t : Triple} {τ : Test} {bonus : ℕ → ℝ}
theorem Test.demand_valid (τ : Test) (t : Triple) (p : ℕ) : (τ.demand t p).valid := by
  rcases τ.split_demand t p with ⟨e,_⟩|⟨l,m,h,hm,_⟩
  · rw [e];trivial
  · rw [h];exact hm

theorem choose_budget (l : LocalBounds τ.shape bonus) (t : Triple) :
    ∃ b : Budget t τ, (∀ p∉pool t, b.q p=0) ∧
      ∀ p, Nat.Prime p → (τ.demand t p).localBounds τ.shape p (bonus p) (b.q p) := by
  have f : ∀ n, ∃ q, 0≤q ∧
      (n∉pool t → q=0) ∧ (Nat.Prime n → (τ.demand t n).localBounds τ.shape n (bonus n) q) := by
    intro n
    by_cases h : Nat.Prime n
    · obtain ⟨q,u⟩ := l n h _ (τ.demand_valid t n)
      refine ⟨q,u.1,?_,fun _ => u⟩
      intro hn
      simp only [pool,mem_union,not_or] at hn
      exact u.2.2.1 (by simp [Test.demand,hn.1.1.1,hn.1.1.2,hn.1.2])
    · exact ⟨0,le_rfl,fun _ => rfl,fun hp => (h hp).elim⟩
  choose q a b c using f
  refine ⟨⟨q,a,?_⟩,b,c⟩
  intro n hp
  rw [← τ.reference];exact (c n hp).2.1

theorem obtain_offer [IsGalois ℚ E] (e : Cover E t τ)
    {b : Budget t τ} (hv : v ∈ above E p) (W : Completion e.fields p v)
    (localCase : (τ.demand t p).localBounds τ.shape p (bonus p) (b.q p)) :
    ∃ k, e.eligible W b (target b bonus p) k := by
  obtain ⟨g,allow,fit⟩ := e.placement W.V
  obtain ⟨hq,doit⟩ := localCase.2.2.2 g allow
  rcases fit with ⟨w,h⟩|⟨pole,h⟩
  · obtain ⟨k,_,eq⟩ := e.prim.eq_pow_of_pow_eq_one h.1
    subst w
    exact ⟨k,e.close_flag W hv hq h,doit e rfl W _ (.inl h)⟩
  · have q0 : b.q p ≤ 0 := by cases g <;> first | exact hq | cases pole
    have f := doit e rfl W 1 (.inr ⟨pole,rfl,h⟩)
    have z : e.ζ^0=1 := pow_zero _
    refine ⟨0,(e.integral_at W hv _).weaken q0,?_⟩
    rw [Cover.flag,z]
    exact f

end
end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}


def network : Finset ℕ := (range 73).filter Nat.Prime
theorem network_prime (h : p∈network) : p.Prime := (mem_filter.mp h).2

/-- The remaining archimedean and scalar estimate, expressed before the
final directed division by log 2. -/
def FeeBounds (τ : Test) (bonus : ℕ → ℝ) :=
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : Triple} {i : ℕ}
    (e : Cover E t τ), τ.uses t i →
    ∀ S : Finset ℕ, network ⊆ S → (∀ p∈S, Nat.Prime p) →
      1000000 * (e.ceiling - τ.shape.d * Real.log t.c + expenses τ.shape S bonus +
        τ.shape.mu*(Real.log t.c-τ.measuredHeight t)) ≤ (τ.src.fee i + (295:ℝ))*Real.log 2

end
end ABC3.Twelve

namespace ABC3.Twelve
open Real NumberField Finset ABC3.Directed
noncomputable section
variable {t : Triple} {τ : Test} {i : ℕ}

theorem Profile.mass_tight (B : Profile) : B.M < 7/5 := by
  have a : B.massBox.hi * 5 < (S:ℤ)*7 := by cases B <;> decide +kernel
  have k : (B.massBox.hi:ℝ) * 5 < (S:ℝ)*7 := by exact_mod_cast a
  apply lt_of_mul_lt_mul_left _ ABC3.Directed.positive.le
  linarith only [B.mass_enclosure.2,k]

theorem Test.cubic_range (use : τ.uses t i) :
    log t.c - 25/2*log 2 ≤ τ.measuredHeight t := by
  have h := bits_mono t.hc t.twice
  rw [bits_mul (by decide) t.hb,bits_two] at h
  have v := mul_le_mul_of_nonneg_right h ln2.le
  rw [log_from_bits,add_mul,one_mul,log_from_bits] at v
  cases τ
  all_goals try (norm_num [Test.measuredHeight,Test.left,Test.right,Test.sum,Leg.weight]; linarith only [v,ln2])
  have f := Test.first_loss (show 5 ≤ i from use.1) (Test.applicable _ use) use.2.2
  have a := bits_mono t.hc f
  rw [bits_mul (by positivity) t.ha, bits_pow,bits_two] at a
  have u := mul_le_mul_of_nonneg_right a ln2.le
  rw [log_from_bits,add_mul,mul_one,log_from_bits] at u
  push_cast at u
  norm_num [Test.measuredHeight,Test.left,Test.right,Test.sum,Leg.weight]
  linarith only [v,u]

theorem lower36 (big : 2^36 ≤ t.c) : 36*log 2 ≤ log t.c := by
  have z := bits_mono (pow_pos (by decide : 0 < 2) 36) big
  rw [bits_pow,bits_two,mul_one] at z
  have h := mul_le_mul_of_nonneg_right z ln2.le
  rw [log_from_bits] at h
  exact_mod_cast h

namespace Cover
variable {E : Type} [Field E] [NumberField E] (e : Cover E t τ)

theorem admissible36 (use : τ.uses t i) (big : 2^36 ≤ t.c)
    (b : Budget t τ) (idx : ℕ → FinitePlace E → ℕ)
    {L : Finset ℕ} (hs : ∀ p∈L, Nat.Prime p) (base : pool t ⊆ L)
    (support : ∀ p∉L, b.q p=0) (close : e.Close b idx L) :
    H.admissible (e.arrange b idx) τ.shape.bands L := by
  constructor
  · intro p v _
    exact ⟨div_nonneg (b.nonneg _) (by norm_num),fun h => by simp [arrange,support p h],
      e.flag_nonzero _,e.flag_size _⟩
  intro x hx
  rw [e.arrange_total b idx L hs,Profile.mass]
  linarith only [τ.shape.mass_tight,lower36 big,Test.cubic_range use,
    e.arrange_line b idx hs close hx,b.total hs base,Stability.log12,log_two_gt_d9]

variable [IsGalois ℚ E]
theorem compare36 (external : H.IndependentOrders) {i : ℕ}
    (use : τ.uses t i) (big : 2^36 ≤ t.c)
    {seed : Finset ℕ} (hs : ∀ p∈seed, Nat.Prime p) (base : pool t ⊆ seed)
    (b : Budget t τ) (support : ∀ p∉seed, b.q p=0)
    (A : ℕ → ℝ)
    (localProof : ∀ p, ∀ v ∈ above E p, ∀ W : Completion e.fields p v, ∃ k, e.eligible W b (A p) k) :
    ∃ S : Finset ℕ, seed ⊆ S ∧ (∀ p∈S, Nat.Prime p) ∧
      (∑ p ∈ S, Real.log p * net b A p) ≤ e.ceiling := by
  classical
  let _ := e.totallyComplex
  obtain ⟨W,hW⟩ := external E e.fields
  have chooseIdx : ∀ p v, ∃ k : ℕ, ∀ hp : Nat.Prime p, ∀ hv : v∈above E p,
      e.eligible (W p hp v hv) b (A p) k := by
    intro p v
    by_cases g : Nat.Prime p ∧ v∈above E p
    · obtain ⟨k,d⟩ := localProof p v g.2 (W p g.1 v g.2)
      exact ⟨k,fun _ _ => d⟩
    · exact ⟨0,fun hp hv => (g ⟨hp,hv⟩).elim⟩
  choose idx hi using chooseIdx
  have close : e.Close b idx seed :=
    fun p hp v hv => e.local_close _ (hi p v (hs p hp) hv) hv
  have good := e.admissible36 use big b idx hs base support close
  have main := hW τ.shape.bands e.marks (e.arrange b idx) seed τ.shape.good
    e.marks_good hs good (net b A) (fun p hp v hv => e.net_local _ (hi p v hp hv))
  obtain ⟨S,hS,sp,g⟩ := main
  rw [H.finite_eq S sp] at g
  exact ⟨S,hS,sp,g⟩


end Cover

def extraSource (s : Source) : Source := {s with fees:=s.fees.map (·+295)}
theorem fee_count (τ : Test) : τ.src.fees.length=40 := by cases τ <;> rfl
theorem extra_fee (τ : Test) (h : i < 40) :
    (extraSource τ.src).fee i=τ.src.fee i+295 := by
  have u : i < τ.src.fees.length := by rwa [fee_count]
  simp [extraSource,Source.fee,List.getElem?_map,List.getElem?_eq_getElem u]

theorem transfer36 (spec : H.IndependentOrders) {bonus : ℕ → ℝ}
    (l : LocalBounds τ.shape bonus) (f : FeeBounds τ bonus)
    (use : τ.uses t i) (big : 2^36 ≤ t.c) :
    (extraSource τ.src).estimate i t := by
  obtain ⟨K,⟨e⟩⟩ := Cover.exists_field t τ
  let _ : NumberField K := NumberField.mk
  obtain ⟨b,s,h⟩ := choose_budget l t
  let seed := pool t ∪ network
  have sp : ∀ p∈seed, Nat.Prime p := fun p hp =>
    (mem_union.mp hp).elim (fun a => prime_pool a) network_prime
  obtain ⟨S,hS,pr,cmp⟩ := e.compare36 spec use big sp subset_union_left b
    (fun p hp => s p (fun k => hp (mem_union_left _ k))) (target b bonus)
    (fun p _ hv W => obtain_offer e hv W (h p W.V.prime))
  have fee := f e use S (Subset.trans subset_union_right hS) pr
  rw [account b bonus (Subset.trans subset_union_left hS)] at cmp
  rw [Source.estimate,extra_fee τ (Test.applicable _ use),Int.cast_add,Int.cast_ofNat,
    ← mul_le_mul_iff_left₀ ln2,add_mul,mul_assoc,log_from_bits]
  change τ.src.bill t*log 2 ≤ _ + (τ.src.d:ℝ)*_
  rw [τ.drift]
  have g := mul_le_mul_of_nonneg_right τ.shape.slope_budget
    (log_nonneg (show 1 ≤ (t.c:ℝ) by exact_mod_cast t.hc))
  linarith only [cmp,fee,g,lower36 big,ln2]

end
end ABC3.Twelve

