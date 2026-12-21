import ABC3.TwelveSpectrum
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

open Period
def position (j : ℕ) : Fin 2 := if j=1 then 0 else 1
def Strip.label (d : Strip) (b : Bool) : Label := (position d.j,b)
theorem rep_position {j : ℕ} (h : j∈names) : rep (position j)=j := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

namespace H
/-- Evaluated rows indexed by the real embedding and the name of the
mark. The height bound is on the archimedean part of each pullback.
The finite content is left in every pivot. -/
structure Marks (E : Type) [Field E] where
  metric : E
  circle : Bool
  row : ℕ → ℕ → E × E
  height : ℕ → ℕ → ℝ

def integralPair (r : E × E) := ∀ w : FinitePlace E, w r.1 ≤ 1 ∧ w r.2 ≤ 1
def primitivePair (r : E × E) := ∀ w : FinitePlace E, max (w r.1) (w r.2)=1

def Marks.good (M : Marks E) (C : Fields E) (D : Schedule) :=
  det M.metric ≠ 0 ∧ metricCompatible M.metric ∧
  ∀ d∈D.pieces, M.row d.j d.i ≠ 0 ∧ integralPair (M.row d.j d.i) ∧
    (M.circle → realLine (M.row d.j d.i)) ∧
    ∀ g : E ≃ₐ[ℚ] E, g.toAlgHom.comp C.F.val =
        (C.σ (d.label false)).toAlgHom.comp C.F.val →
      archHeight M.metric (pull g (M.row d.j d.i)) ≤ M.height d.j d.i

def Marks.cost (M : Marks E) (D : Schedule) :=
  (D.pieces.map (fun d => d.mass * M.height d.j d.i)).sum

structure BasisRows (E : Type) [Field E] where
  first : E × E
  second : E × E
  coords : Label → ℕ → E × E

def combine (f g x : E × E) : E × E :=
  (x.1*f.1+x.2*g.1,x.1*f.2+x.2*g.2)

def BasisRows.good (B : BasisRows E) (C : Fields E) (M : Marks E) (D : Schedule)
    (flag : E × E) (w : ℚ) : Prop :=
  B.first.1∈C.L ∧ B.first.2∈C.L ∧ B.second.1∈C.L ∧ B.second.2∈C.L ∧
  integralPair B.first ∧ integralPair B.second ∧
  (∀ v : FinitePlace E, v (wedge B.first B.second)=1) ∧
  (0<w → wedge flag B.first=0) ∧
  ∀ d∈D.pieces, ∀ b, let i := d.label b
    combine (rowMap (C.σ i).toAlgHom.toRingHom B.first)
      (rowMap (C.σ i).toAlgHom.toRingHom B.second) (B.coords i d.i) = M.row d.j d.i

def admissible (f : Flags E) (D : Schedule) (seed : Finset ℕ) :=
  (∀ p, ∀ v ∈ above E p, 0≤f.w p v ∧ (p∉seed → f.w p v=0) ∧
    f.vec p v ≠ 0 ∧ primitivePair (f.vec p v)) ∧ f.robust seed (D.total/2)

/-- Continuous tests restricted to half-open subintervals. A finite
list can superpose terms of both signs. -/
structure Piece where
  l : ℚ
  h : ℚ
  f : ℝ → ℝ

def Piece.valid (r : Piece) (d : Strip) :=
  d.start ≤ r.l ∧ r.l ≤ r.h ∧ r.h ≤ d.stop ∧ Continuous r.f
def Piece.atRat (r : Piece) (z : ℚ) := if r.l ≤ z ∧ z < r.h then r.f z else 0
def Piece.value (r : Piece) := area r.l r.h r.f
def readings (g : Strip → List Piece) (d : Strip) (z : ℚ) :=
  ((g d).map (fun r => r.atRat z)).sum
def integral (D : Schedule) (g : Strip → List Piece) :=
  (D.pieces.map (fun d => ((g d).map Piece.value).sum)).sum

variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {π : E} {i : Label} {H : Completion C p v}

/-- The first reading at a preceding slot after clearing the common
negative shift. The indices on this orbit are lags from the high slot. -/
def vanish (O : H.Orbit π i P) (u : Lag) (x : ℚ) (hx : 0 ≤ x)
    (r : E × E) (X Y : P.S) :=
  O.lift.eval r.1 * O.low u ⟨P.T x,P.bracket _ hx⟩ * O.low u X +
    O.lift.eval r.2 * O.low u Y = 0

def earlier (O : H.Orbit π i P) (D : Schedule) (B : BasisRows E) (z x : ℚ)
    (X Y : R) :=
  ∀ hX : X ∈ P.S, ∀ hY : Y ∈ P.S, ∀ hx : 0≤x, ∀ u : Lag, H.prior i u →
    ∀ l ∈ D (rep u.label.1), l.inside (z/u.power p) →
      vanish O u x hx (B.coords u.label l.i) ⟨X,hX⟩ ⟨Y,hY⟩

def tests (O : H.Orbit π i P) (D : Schedule) (B : BasisRows E)
    (d : Strip) (z x : ℚ) (r : ℕ → ℚ) :=
  P.Reads (earlier O D B z x)
    (P.T (x/2)*O.lift.ι (B.coords i d.i).1)
    (P.T (-(x/2))*O.lift.ι (B.coords i d.i).2) d.k r

/-- An integrated lower bound on the volume, averaged over the two
extensions of each real embedding. We require the same minorant on both.
No information from prior slots beyond their first kernels is required. -/
def pays (H : Completion C p v) (π : E) (D : Schedule) (B : BasisRows E)
    (w : ℚ) (A : ℝ) : Prop :=
  ∃ g : Strip → List Piece,
    (∀ d∈D.pieces, ∀ r∈g d, r.valid d) ∧
    (∀ d∈D.pieces, ∀ b : Bool, ∀ z : ℚ, d.inside z →
      ∀ {R K : Type} [CommRing R] [Field K] {P : Slot R K},
      ∀ O : H.Orbit π (d.label b) P, ∀ r, tests O D B d z (z*w) r →
        readings g d z ≤ (amount d.k r:ℝ)) ∧ A ≤ integral D g

end H
end
end ABC3.Twelve

/-! The special case of independent orders used here (H, Theorem 10.2
and the coefficient change of Lemma 10.3). The external proposition
SpectralInequality is stated below in terms of observed volumes.
Its use via integrated minorants is proved at the end of this file. The coefficient fields, labels, periods, flags,
marks and profiles remain arbitrary under the conditions below.

We multiply the height inequality by two. The four embeddings of
the coefficient field are paired above the two real embeddings.
The evaluation orders and rows are the same within each pair. We use
the order profile itself as envelope. On the real-line branch the
two sides of every conjugation component can be grouped for equal
marks. Elsewhere only pieces of the same automorphism are grouped.
-/
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

namespace H
open scoped Classical

def intersect (q : ℕ) (a b : Strip) : ℝ :=
  let l := max a.lower (q*b.lower)
  let h := min a.upper (q*b.upper)
  if l<h then area l h (fun _ => 1) else 0

def link (H : Completion C p v) (u : E) (s : ℕ) (i j : Label) :=
  if C.pairedAt H.V (p^s) i j then (H.contact u 0 s i j : ℝ) else 0

def links (H : Completion C p v) (u : E) (s : ℕ) (a b : Strip) :=
  (link H u s (a.label false) (b.label false) + link H u s (a.label false) (b.label true) +
   link H u s (a.label true) (b.label false) + link H u s (a.label true) (b.label true))/2

/-- Each unordered pair is counted once, at the higher frequency.
The endpoints in Schedule.good imply p^11 ≥ 2048 ≥ sup frequency.
Coincident labels above a real embedding are separated in localTest. -/
def contacts (H : Completion C p v) (u : E) (D : Schedule) :=
  ((List.range 11).map fun s =>
   (D.pieces.map fun a =>
    (D.pieces.map fun b =>
      if 0<s ∨ b.j<a.j then
        links H u s a b * a.k * b.k * intersect (p^s) a b
      else 0).sum).sum).sum

def different (H : Completion C p v) (u : E) (D : Schedule) :=
  (D.pieces.map fun a =>
    ((Completion.different H u (a.label false):ℝ)+Completion.different H u (a.label true))/2 * a.k * a.mass).sum

def localTest (H : Completion C p v) (D : Schedule) (M : Marks E)
    (f : Flags E) (r : ℝ) : Prop :=
  (∀ j : Fin 2, ∀ b : Bool, ¬ C.pairedAt H.V 1 (j,b) (j,!b)) ∧
  ∃ u : E, H.Uniform u ∧ ∃ B : BasisRows E, B.good C M D (f.vec p v) (f.w p v) ∧
    ∃ A : ℝ, pays H u D B (f.w p v) A ∧
      r ≤ A - contacts H u D/2 - different H u D/4 -
        2*f.w p v * archHeight M.metric (f.vec p v)

def finite (E : Type) [Field E] [NumberField E] (S : Finset ℕ) (r : ℕ → ℝ) :=
  (∑ p ∈ S, ∑ v ∈ above E p, weight v p * r p) / degree E

abbrev Places (C : Fields E) :=
  ∀ (p : ℕ), p.Prime → ∀ v ∈ above E p, Completion C p v

def comparison (C : Fields E) (W : Places C) : Prop :=
  ∀ (D : Schedule) (M : Marks E) (f : Flags E) (seed : Finset ℕ),
    D.good → M.good C D → (∀ p∈seed, Nat.Prime p) → admissible f D seed →
    ∀ r : ℕ → ℝ,
      (∀ p hp v hv, localTest (W p hp v hv) D M f (r p)) →
      ∃ S : Finset ℕ, seed ⊆ S ∧ (∀ p∈S, Nat.Prime p) ∧
        finite E S r ≤ M.cost D + infinity D M.circle

/-- The minorant formulation derived below from SpectralInequality. In particular, all lattice arguments, choices
of marks, stability checks and finite arithmetic belong to the application.
Each comparison uses a finite superset of the supplied seed since the
actual gains, finite contents and support of weights are finite. -/
def IndependentOrders : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E],
    ∀ C : Fields E, ∃ W : Places C, comparison C W

theorem finite_eq (S : Finset ℕ) (hp : ∀ p∈S, Nat.Prime p) (r : ℕ → ℝ) :
    finite E S r = ∑ p ∈ S, Real.log p * r p := by
  rw [finite,div_eq_iff (degree_pos E).ne',sum_mul]
  refine sum_congr rfl ?_
  intro p h
  rw [← sum_mul,sum_weights E (hp p h).pos]
  ring

end H
end
end ABC3.Twelve

/-! From the volume inequality to bounds certified at rational frequencies. -/

namespace ABC3.Twelve.H
open NumberField MeasureTheory Set Filter Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}
  {D : Schedule} {d : Strip} {a : Piece} {L : List Piece}

/-- Densities use the frequency variable and include its reciprocal-square
Jacobian. The zero extension permits addition of pieces with distinct endpoints. -/
def Piece.density (a : Piece) : ℝ → ℝ :=
  (Ico (a.l:ℝ) a.h).indicator (fun x => a.f x / x^2)

def regular (f : ℝ → ℝ) :=
  Integrable f ∧ (∀ᵐ x : ℝ, ContinuousAt f x)

theorem negligible (a : ℝ) : ∀ᵐ x : ℝ, x≠a := by
  rw [ae_iff]
  simp

theorem Piece.regular_density (l : 0<d.start) (h : a.valid d) : regular a.density := by
  obtain ⟨u,_,_,c⟩ := h
  have p : 0<(a.l:ℝ) := by exact_mod_cast l.trans_le u
  refine ⟨?_,?_⟩
  · apply (integrable_indicator_iff measurableSet_Ico).mpr
    have w : ContinuousOn (fun x => a.f x/x^2) (Icc (a.l:ℝ) a.h) := by
      intro x hx
      have y : 0<x := p.trans_le hx.1
      exact ((c.continuousAt).div (continuousAt_id.pow 2) (by
        change x^2≠0;positivity)).continuousWithinAt
    exact w.integrableOn_Icc.mono_set Ico_subset_Icc_self
  filter_upwards [negligible a.l,negligible a.h] with x x₁ x₂
  rcases lt_or_gt_of_ne x₁ with left|right
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [gt_mem_nhds left] with y h
    rw [density,indicator_of_notMem (by exact fun w => (not_le.mpr h) w.1)]
  rcases lt_or_gt_of_ne x₂ with low|high
  · have u : 0<x := p.trans right
    have v : ContinuousAt (fun z => a.f z/z^2) x :=
      c.continuousAt.div (continuousAt_id.pow 2) (by change x^2≠0;positivity)
    apply v.congr
    filter_upwards [Ioo_mem_nhds right low] with y m
    rw [density,indicator_of_mem (show y ∈ Ico (a.l:ℝ) a.h from ⟨m.1.le,m.2⟩)]
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [lt_mem_nhds high] with y h
    rw [density,indicator_of_notMem (by exact fun w => (not_lt.mpr h.le) w.2)]

theorem Piece.integral_density (h : a.valid d) : (∫ x, a.density x)=a.value := by
  rw [Piece.density,MeasureTheory.integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc,Piece.value,area,intervalIntegral.integral_of_le
      (by exact_mod_cast h.2.1)]

theorem Piece.density_rat (a : Piece) (z : ℚ) : a.density z=a.atRat z/(z:ℝ)^2 := by
  simp only [density,indicator,mem_Ico,Rat.cast_le,Rat.cast_lt,atRat]
  split <;> simp

end
end ABC3.Twelve.H

namespace ABC3.Twelve.H
open NumberField MeasureTheory Set Filter Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}
  {D : Schedule} {d : Strip} {a : Piece} {L : List Piece}

def density (L : List Piece) (x : ℝ) := (L.map (fun a => a.density x)).sum

theorem complete_integral (l : 0<d.start) (h : ∀ a∈L, a.valid d) :
    regular (density L) ∧ (∫ x, density L x)=(L.map Piece.value).sum := by
  induction L with
  | nil =>
    have z : density []=fun _ => 0 := by funext x;simp [density]
    rw [z]
    exact ⟨⟨integrable_zero _ _ _,Filter.Eventually.of_forall (fun _ => continuousAt_const)⟩,by simp⟩
  | cons a L ih =>
    have hv := h a List.mem_cons_self
    have rv := Piece.regular_density l hv
    obtain ⟨rt,e⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m))
    have eq : density (a::L)=(fun x => a.density x+density L x) := by
      funext x;simp [density]
    rw [eq]
    refine ⟨⟨rv.1.add rt.1,?_⟩,?_⟩
    · filter_upwards [rv.2,rt.2] with x u v
      exact u.add v
    · rw [MeasureTheory.integral_add rv.1 rt.1,Piece.integral_density hv,e,List.map_cons,List.sum_cons]

theorem rational_mono {f h : ℝ → ℝ} (a : regular f) (b : regular h)
    (point : ∀ q : ℚ, f q ≤ h q) : (∫ x, f x) ≤ ∫ x, h x := by
  apply integral_mono_ae a.1 b.1
  filter_upwards [a.2,b.2] with x u v
  by_contra! hx
  have near := v.tendsto.eventually_lt u.tendsto hx
  have dense : x∈closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast x
  obtain ⟨_,e,⟨q,rfl⟩⟩ := mem_closure_iff_nhds.mp dense _ near
  exact (point q).not_gt e

theorem density_rat (L : List Piece) (q : ℚ) :
    density L q = (L.map (fun a => a.atRat q)).sum/(q:ℝ)^2 := by
  induction L with
  | nil => simp [density]
  | cons a L ih =>
    rw [density,List.map_cons,List.sum_cons,Piece.density_rat,← density,ih,
      List.map_cons,List.sum_cons,add_div]

theorem outside (h : ∀ a∈L, a.valid d) {q : ℚ} (z : ¬d.inside q) :
    density L q=0 := by
  have f : L.map (fun a => a.atRat q)=L.map (fun _ => (0:ℝ)) := by
    refine List.map_congr_left ?_
    intro a ha
    obtain ⟨k,_,w,_⟩ := h a ha
    exact ite_eq_right (show ¬ (a.l≤q ∧ q<a.h) by
      intro v;exact z ⟨k.trans v.1,v.2.trans_le w⟩)
  rw [density_rat,f]
  simp

end
end ABC3.Twelve.H

namespace ABC3.Twelve.H
open NumberField MeasureTheory Set Filter Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}
  {D : Schedule} {d : Strip} {a : Piece} {L : List Piece}

open Period

/-- A reading in an actual component at a rational frequency. The
coefficients are those of the (possibly nonprimitive) marked row.
The function value includes the density of du/u². -/
def sample (W : Completion C p v) (π : E) (D : Schedule)
    (B : BasisRows E) (w : ℚ) (d : Strip) (b : Bool) (u : ℚ) (value : ℝ) : Prop :=
  ∃ (R K : Type) (_ : CommRing R) (_ : Field K) (P : Slot R K)
    (O : W.Orbit π (d.label b) P) (r : ℕ → ℚ),
    tests O D B d u (u*w) r ∧ value=(amount d.k r:ℝ)/(u:ℝ)^2

abbrev Densities := Strip → Bool → ℝ → ℝ

/-- The fixed ordering of requests gives continuous pivots away from a
finite set of changes of the active slots. Only almost everywhere
continuity and the rational readings are needed below. -/
def measuredAt (W : Completion C p v) (π : E) (D : Schedule)
    (B : BasisRows E) (w : ℚ) (f : Densities) :=
  ∀ d∈D.pieces, ∀ b : Bool, regular (f d b) ∧
    ∀ u : ℚ, (d.inside u → sample W π D B w d b u (f d b u)) ∧
      (¬d.inside u → f d b u=0)

def fullVolume (D : Schedule) (f : Densities) :=
  (D.pieces.map (fun d => (∫ x, f d false x)+(∫ x, f d true x))).sum

variable {W : Completion C p v} {π : E} {B : BasisRows E} {w : ℚ} {f : Densities}

theorem start_pos (good : D.good) (hd : d∈D.pieces) : 0<d.start := by
  obtain ⟨j,h,m⟩ := List.mem_flatMap.mp hd
  have a : 0<d.l := lt_of_lt_of_le (by decide) ((good j h).2 d m).2.2.2.1
  unfold Strip.start;positivity

theorem minorant (good : D.good) (h : measuredAt W π D B w f)
    {A : ℝ} (pay : pays W π D B w A) : 2*A≤fullVolume D f := by
  obtain ⟨G,valid,reads,lim⟩ := pay
  apply le_trans (mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℝ)≤2))
  rw [integral,fullVolume,← List.sum_map_mul_left]
  refine List.sum_le_sum ?_
  intro d hd
  obtain ⟨ok,eq⟩ := complete_integral (start_pos good hd) (valid d hd)
  have single (b : Bool) : (∫ x, density (G d) x)≤∫ x, f d b x := by
    refine rational_mono ok (h d hd b).1 ?_
    intro q
    obtain ⟨a,u⟩ := (h d hd b).2 q
    by_cases j : d.inside q
    · obtain ⟨R,K,i,k,P,O,r,t,e⟩ := a j
      rw [e,density_rat]
      exact div_le_div_of_nonneg_right (reads d hd b q j O r t) (sq_nonneg _)
    · rw [outside (valid d hd) j,u j]
  rw [← eq,two_mul]
  exact add_le_add (single false) (single true)

end
end ABC3.Twelve.H

namespace ABC3.Twelve.H
open NumberField MeasureTheory Set Filter Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}
  {D : Schedule} {d : Strip} {a : Piece} {L : List Piece}


variable {W : Completion C p v} {M : Marks E} {f : Flags E}

/-- The local choices are supplied by the application. Over the coefficient
field L the two labels of a fixed real embedding have separate components. -/
structure Frame (W : Completion C p v) (D : Schedule) (M : Marks E) (f : Flags E) where
  π : E
  basis : BasisRows E
  unit : W.Uniform π
  fit : basis.good C M D (f.vec p v) (f.w p v)
  separate : ∀ j : Fin 2, ∀ b : Bool, ¬C.pairedAt W.V 1 (j,b) (j,!b)

def Frame.adjusted (a : Frame W D M f) (g : Densities) :=
  (fullVolume D g - (2*contacts W a.π D)/2 - (2*different W a.π D)/4)/4 -
    f.w p v * archHeight M.metric (f.vec p v)

def weighted (E : Type) [Field E] [NumberField E] (S : Finset ℕ)
    (G : ℕ → FinitePlace E → ℝ) :=
  (∑ p∈S, ∑ v∈above E p, weight v p * G p v) / degree E

/-- Independent orders and relative change of coefficients, in volume
form. The four embeddings have order profiles constant in pairs. As in
the paper the coefficient of the local different is one fourth. The
averages of the two labels are undone in Frame.adjusted. No lower bounds
on volumes or numerical certificates occur in this input. -/
def volumeForm (C : Fields E) (W : Places C) :=
  ∀ (D : Schedule) (M : Marks E) (f : Flags E) (seed : Finset ℕ),
    D.good → M.good C D → (∀ p∈seed, Nat.Prime p) → admissible f D seed →
    ∀ F : ∀ p hp v hv, Frame (W p hp v hv) D M f,
    ∃ S : Finset ℕ, seed⊆S ∧ (∀ p∈S, Nat.Prime p) ∧
    ∃ G : ℕ → FinitePlace E → ℝ,
      (∀ p∈S, ∀ hp v hv, ∃ g : Densities,
        measuredAt (W p hp v hv) (F p hp v hv).π D (F p hp v hv).basis (f.w p v) g ∧
        G p v=(F p hp v hv).adjusted g) ∧
      weighted E S G ≤ (M.cost D + infinity D M.circle)/2

/-- External input. H, Theorem 10.2 and Lemma 10.3, with integral
representatives and the volume and embedding conventions above. -/
def SpectralInequality : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E],
    ∀ C : Fields E, ∃ W : Places C, volumeForm C W

theorem frame_of_test (good : D.good) {x : ℝ} (h : localTest W D M f x) :
    ∃ F : Frame W D M f, ∀ g : Densities,
      measuredAt W F.π D F.basis (f.w p v) g → x≤2*F.adjusted g := by
  obtain ⟨sep,π,u,B,ok,A,pay,q⟩ := h
  refine ⟨⟨π,B,u,ok,sep⟩,?_⟩
  intro g hg
  have a := minorant good hg pay
  dsimp only [Frame.adjusted]
  linarith only [a,q]

theorem finite_le {S : Finset ℕ} {r : ℕ → ℝ} {G : ℕ → FinitePlace E → ℝ}
    (hp : ∀ p∈S, Nat.Prime p)
    (h : ∀ p∈S, ∀ v∈above E p, r p ≤ 2*G p v) :
    finite E S r ≤ 2*weighted E S G := by
  rw [finite,weighted,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (degree_pos E).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p k
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h p k v hv) (weight_pos (hp p k).pos hv).le

theorem volumeForm.compare {V : Places C} (h : volumeForm C V) : comparison C V := by
  intro D M f seed good hg prime adm r hr
  have a (p) (hp : Nat.Prime p) (v) (hv : v∈above E p) :=
    frame_of_test good (hr p hp v hv)
  choose F e using a
  obtain ⟨S,sub,pr,G,reads,limit⟩ := h D M f seed good hg prime adm F
  have w : finite E S r≤2*weighted E S G := by
    apply finite_le pr
    intro p m v u
    obtain ⟨g,d,a⟩ := reads p m (pr _ m) v u
    rw [a]
    exact e p (pr _ m) v u g d
  exact ⟨S,sub,pr,by linarith only [w,limit]⟩

theorem SpectralInequality.orders (h : SpectralInequality) : IndependentOrders := by
  intro E _ _ _ _ C
  obtain ⟨W,w⟩ := h E C
  exact ⟨W,w.compare⟩

end
end ABC3.Twelve.H

