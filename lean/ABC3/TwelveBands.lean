import ABC3.Directed
import ABC3.FastLog
import ABC3.BoxMul
import ABC3.Angle
import ABC3.Stability
import ABC3.NoCommon
import ABC3.Jacobi
import ABC3.Frame
import ABC3.CubicTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.FinCases

/-! The two 12-fold profiles used by the five source estimates.
Every frequency endpoint is an integer divided by 200. -/
namespace ABC3.Twelve
open Real ABC3.Directed

inductive Profile
  | first
  | second
  deriving Repr, DecidableEq, Inhabited

structure Strip where
  j : ℕ
  i : ℕ
  k : ℕ
  l : ℕ
  h : ℕ
  deriving Repr, DecidableEq, Inhabited

noncomputable def Strip.lower (d : Strip) : ℝ := d.l / 200
noncomputable def Strip.upper (d : Strip) : ℝ := d.h / 200
def Strip.mid (d : Strip) := (2*d.i+1)*1200
def Strip.pivot (d : Strip) := max d.l (min d.h d.mid)
noncomputable def Strip.center (d : Strip) : ℝ := d.mid / 200
noncomputable def Strip.cut (d : Strip) : ℝ := d.pivot / 200
def Strip.ok (d : Strip) : Bool :=
  decide (0 < d.l ∧ d.l < d.h ∧ d.j ∈ ([1,5] : List ℕ) ∧
    1 ≤ d.k ∧ d.k ≤ 3 ∧ (d.k > 1 → d.i = 0 ∧ d.j = 1) ∧
    200*(12*d.i+d.j) ≤ d.l ∧ d.h + 200*d.j ≤ 2400*(d.i+1))

namespace Profile

def w : Profile → ℕ | first => 460 | second => 570
def v : Profile → ℕ | first => 236 | second => 384
def trim : Profile → ℕ | first => 34 | second => 38
def depth (P : Profile) (j : ℕ) : ℕ :=
  match P,j with
  | first,1 => 5 | first,5 => 1
  | second,1 => 3
  | _,_ => 0

def primary (P : Profile) (j : ℕ) : List Strip :=
  if j = 1 then
    [⟨1,0,1,200,1200-P.w⟩, ⟨1,0,2,1200-P.w,1200-P.v⟩, ⟨1,0,3,1200-P.v,1200+P.v⟩,
     ⟨1,0,2,1200+P.v,1200+P.w⟩, ⟨1,0,1,1200+P.w,2200⟩]
  else [⟨j,0,1,j*200,2400-j*200⟩]

def extras (P : Profile) (j : ℕ) : List Strip :=
  (List.range (P.depth j)).map fun u =>
    let i := u+1
    ⟨j,i,1,2400*i+j*200+P.trim*i,2400*(i+1)-j*200-P.trim*i⟩

def bands (P : Profile) (j : ℕ) := P.primary j ++ P.extras j

def all (P : Profile) := [1,5].flatMap (fun j => P.bands j)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem sizes : first.all.length = 12 ∧ second.all.length = 9 := by decide +kernel
theorem valid (P : Profile) : P.all.all Strip.ok := by cases P <;> decide +kernel

theorem band_info (P : Profile) (s : Strip) (h : s ∈ P.all) :
    0 < s.l ∧ s.l < s.h ∧ s.j ∈ ([1,5] : List ℕ) ∧
    1 ≤ s.k ∧ s.k ≤ 3 ∧ (s.k > 1 → s.i = 0 ∧ s.j = 1) ∧
    200*(12*s.i+s.j) ≤ s.l ∧ s.h + 200*s.j ≤ 2400*(s.i+1) := by
  exact of_decide_eq_true (List.all_eq_true.mp P.valid s h)

theorem adjacent_order (P : Profile) (j : ℕ) (h : j ∈ ([1,5] : List ℕ)) :
    (P.bands j).Pairwise (fun a b => a.h ≤ b.l) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> cases P <;> decide +kernel
end Profile

namespace Strip

theorem bounds {d : Strip} (h : d.l ≤ d.h) :
    d.l ≤ d.pivot ∧ d.pivot ≤ d.h := by unfold pivot;omega

theorem cut_bounds {d : Strip} (h : d.l ≤ d.h) :
    d.lower ≤ d.cut ∧ d.cut ≤ d.upper := by
  unfold lower cut upper
  constructor
  · gcongr; exact (bounds h).1
  · gcongr; exact (bounds h).2

theorem center_eq (d : Strip) : d.center = 6*(2*(d.i:ℝ)+1) := by
  unfold center mid
  push_cast;ring

noncomputable section
def mass (d : Strip) := (d.k:ℝ)*(200 / d.l-200 / d.h)
def height (d : Strip) := ((12*d.i+d.j:ℕ):ℝ)*d.mass / 12
def ref (d : Strip) : ℝ :=
  d.k * ((log ((d.pivot:ℝ)/d.l) - log ((d.h:ℝ)/d.pivot))/12 +
    (2*d.i+1:ℕ)*(200/(d.pivot:ℝ) - 200/(d.h:ℝ)))
end

def massBox (d : Strip) := times (sub (rat 200 d.l) (rat 200 d.h)) d.k
def heightBox (d : Strip) := mulRat d.massBox (12*d.i+d.j) 12
def refBox (d : Strip) :=
  times (add (divide (sub (logQ d.pivot d.l) (logQ d.h d.pivot)) 12)
             (times (sub (rat 200 d.pivot) (rat 200 d.h)) (2*d.i+1))) d.k

theorem mass_check {d : Strip} (h : 0 < d.l) (u : d.l ≤ d.h) :
    d.massBox.has d.mass := by
  simpa only [massBox,mass,Nat.cast_ofNat] using
    ((has_rat 200 h).sub (has_rat 200 (h.trans_le u))).times d.k

theorem height_check {d : Strip} (h : 0 < d.l) (u : d.l ≤ d.h) :
    d.heightBox.has d.height := by
  simpa only [heightBox,height,Nat.cast_ofNat] using
    (mass_check h u).mulRat (12*d.i+d.j) (show 0 < 12 by decide)

theorem ref_check {d : Strip} (h : 0 < d.l) (u : d.l ≤ d.h) :
    d.refBox.has d.ref := by
  have hp := h.trans_le (bounds u).1
  have hh := h.trans_le u
  have a := ((has_logQ hp h).sub (has_logQ hh hp)).divide (show 0 < 12 by decide)
  have b := ((has_rat 200 hp).sub (has_rat 200 hh)).times (2*d.i+1)
  simpa only [refBox,ref,Nat.cast_ofNat] using (a.add b).times d.k

end Strip
namespace Profile
noncomputable section
def M (P : Profile) := (P.all.map Strip.mass).sum
def d (P : Profile) := (P.all.map Strip.height).sum
def mu (P : Profile) := (P.all.map Strip.ref).sum - 2*log 2/12
end

def massBox (P : Profile) := total P.all Strip.massBox
def dBox (P : Profile) := total P.all Strip.heightBox
def muBox (P : Profile) := sub (total P.all Strip.refBox) (mulRat two 2 12)
theorem mass_enclosure (P : Profile) : P.massBox.has P.M := by
  apply has_total
  intro s hs
  exact Strip.mass_check (P.band_info s hs).1 (P.band_info s hs).2.1.le
theorem d_enclosure (P : Profile) : P.dBox.has P.d := by
  apply has_total
  intro s hs
  exact Strip.height_check (P.band_info s hs).1 (P.band_info s hs).2.1.le
theorem mu_enclosure (P : Profile) : P.muBox.has P.mu := by
  have a : (total P.all Strip.refBox).has (P.all.map Strip.ref).sum := by
    apply has_total
    intro s hs
    exact Strip.ref_check (P.band_info s hs).1 (P.band_info s hs).2.1.le
  have b : (mulRat two 2 12).has (2*log 2/12) := by
    simpa only [Nat.cast_ofNat] using has_two.mulRat 2 (show 0 < 12 by decide)
  exact a.sub b
end Profile
end ABC3.Twelve

