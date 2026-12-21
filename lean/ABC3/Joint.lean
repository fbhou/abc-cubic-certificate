import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ABC3.Joint
open Finset
variable {R T ι : Type*} [CommRing R] [CommRing T] [IsDomain T] [DecidableEq ι]

/-- Simultaneous first kernels. No comaximality hypothesis on the generators. -/
theorem kernels (s : Finset ι) (θ : ι → R →+* T) (η : ι → R)
    (ker : ∀ i ∈ s, ∀ x, θ i x = 0 ↔ η i ∣ x)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → θ i (η j) ≠ 0)
    (X : R) (zero : ∀ i ∈ s, θ i X = 0) :
    (∏ i ∈ s, η i) ∣ X := by
  induction s using Finset.induction_on generalizing X with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨y, rfl⟩ := (ker a (mem_insert_self ..) X).mp (zero a (mem_insert_self ..))
    rw [prod_insert ha]
    apply mul_dvd_mul_left
    apply ih (fun i hi => ker i (mem_insert_of_mem hi))
      (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    intro i hi
    have e := zero i (mem_insert_of_mem hi)
    rw [map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left
      (sep i (mem_insert_of_mem hi) a (mem_insert_self ..) (by rintro rfl; contradiction))

/-- The correction argument of §6. The high-slot valuation ideal is J.
A low-slot divisibility comparison supplies the required integral lifts. -/
theorem lift (s : Finset ι) (θ : ι → R →+* T) (η : ι → R)
    (ker : ∀ i ∈ s, ∀ x, θ i x = 0 ↔ η i ∣ x)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → θ i (η j) ≠ 0)
    (surj : ∀ i ∈ s, Function.Surjective (θ i)) (X β : R)
    (div : ∀ i ∈ s, θ i β * (∏ j ∈ s.erase i, θ i (η j)) ∣ θ i X)
    (J : Ideal R) (hβ : β ∈ J) (hp : ∏ i ∈ s, η i ∈ J) : X ∈ J := by
  classical
  have ex : ∀ i ∈ s, ∃ y : R, θ i X = θ i (β * ((∏ j ∈ s.erase i, η j) * y)) := by
    intro i hi
    obtain ⟨z,hz⟩ := div i hi
    obtain ⟨y,rfl⟩ := surj i hi z
    refine ⟨y, ?_⟩
    rw [hz,map_mul,map_mul,map_prod,mul_assoc]
  choose! y hy using ex
  let term := fun i => β * ((∏ j ∈ s.erase i, η j) * y i)
  have zero : ∀ i ∈ s, θ i (X - ∑ j ∈ s, term j) = 0 := by
    intro i hi
    rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i hi]
    · exact sub_eq_zero.mpr (hy i hi)
    · intro j _ hji
      have h : η i ∣ ∏ k ∈ s.erase j, η k :=
        Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm hji,hi⟩)
      exact (ker i hi _).mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  obtain ⟨u,hu⟩ := kernels s θ η ker sep _ zero
  have hsub : X - ∑ i ∈ s, term i ∈ J := hu.symm ▸ J.mul_mem_right u hp
  have hsum : ∑ i ∈ s, term i ∈ J := J.sum_mem (fun i _ => J.mul_mem_right _ hβ)
  simpa using J.add_mem hsub hsum

end ABC3.Joint

