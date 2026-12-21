import ABC3.SieveFactors
import ABC3.SieveBook
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}


def Key.test (a : Key) :=
  decide (2≤a.p ∧ 0<a.lo ∧ 2^a.lo≤a.p^scale ∧ a.p^scale≤2^a.hi ∧ a.p≤293)

theorem Key.valid (h : g.test) : g.accurate := by
  obtain ⟨p,l,a,b,_⟩ := (of_decide_eq_true h)
  refine ⟨p,l,?_,?_⟩
  · have f := bits_mono (by positivity) a
    rw [bits_pow,bits_pow,bits_two,mul_one] at f
    exact f
  · have f := bits_mono (pow_pos (by omega : 0<g.p) scale) b
    rw [bits_pow,bits_pow,bits_two,mul_one] at f
    exact f

theorem inventory_of {T : List Key} (sorted : T.Pairwise (fun a b => a.p<b.p))
    (tests : T.all Key.test)
    (complete : (List.range 294).all (fun p => decide (p.Prime → p ∈ T.map Key.p))) :
    Inventory T := by
  constructor
  · intro g m;exact Key.valid (List.all_eq_true.mp tests _ m)
  intro i g ig p prime lt
  have m := List.mem_of_getElem? ig
  have h : g.p≤293 := (of_decide_eq_true (List.all_eq_true.mp tests _ m)).2.2.2.2
  have v := of_decide_eq_true (List.all_eq_true.mp complete p (List.mem_range.mpr (by omega)))
  obtain ⟨a,ha,e⟩ := List.mem_map.mp (v prime)
  obtain ⟨j,hj,hq⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨h₁,h₂⟩ := List.getElem?_eq_some_iff.mp ig
  have le : j < i := by
    by_contra! w
    rcases w.eq_or_lt with rfl|k
    · rw [← h₂, hq,e] at lt;omega
    · have u := List.pairwise_iff_getElem.mp sorted i j h₁ hj k
      rw [h₂,hq,e] at u;omega
  exact ⟨a,List.mem_take_iff_getElem.mpr ⟨_,lt_min le hj,hq⟩,e⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem catalog : Inventory keys :=
  inventory_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

end
end ABC3.Sieve
