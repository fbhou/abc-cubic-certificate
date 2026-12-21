import ABC3.SieveSound
namespace ABC3.Sieve
open UniqueFactorizationMonoid
noncomputable section
variable {t : Triple} {P : Prices} {z : Sector} {s : State} {j : Side}
  {d : Ticket} {r : Row} {g : Key} {a : Mark} {q n i : ℕ}

open Finset

def splitLeg (j : Side) (x : ℕ) : List Atom :=
  x.primeFactors.toList.map (fun p => ⟨p,j,x.factorization p⟩)

def factors (t : Triple) :=
  splitLeg .a t.a ++ splitLeg .b t.b ++ splitLeg .c t.c

@[simp] theorem split_names (j : Side) (x : ℕ) :
    (splitLeg j x).map Atom.p=x.primeFactors.toList := by
  simp [splitLeg,Function.comp_def]

theorem valid_atom {e : Atom} (h : e ∈ factors t) : e.valid := by
  simp only [factors,List.mem_append,splitLeg,List.mem_map,Finset.mem_toList] at h
  rcases h with (⟨_,u,rfl⟩|⟨_,u,rfl⟩)|⟨_,u,rfl⟩ <;>
    exact ⟨(Nat.mem_primeFactors.mp u).1,ABC3.mult_pos u⟩

theorem unique_names (t : Triple) : ((factors t).map Atom.p).Nodup := by
  have ab := Finset.disjoint_left.mp t.cop.disjoint_primeFactors
  have ac := Finset.disjoint_left.mp t.ac.disjoint_primeFactors
  have bc := Finset.disjoint_left.mp t.bc.disjoint_primeFactors
  simp only [factors,List.map_append,split_names,List.nodup_append,Finset.nodup_toList,
    List.mem_append,Finset.mem_toList]
  exact ⟨⟨trivial,trivial,by rintro _ h _ w rfl;exact ab h w⟩,trivial,by
    rintro _ (a|b) _ c rfl
    · exact ac a c
    · exact bc b c⟩

theorem even_name (t : Triple) : 2∈(factors t).map Atom.p := by
  simp only [factors,List.map_append,split_names,List.mem_append,Finset.mem_toList,
    Nat.mem_primeFactors, Nat.prime_two,true_and]
  have := t.add;have := t.ha;have := t.hb;have := t.hc;omega

theorem split_full (j k : Side) {x : ℕ} (h : 0<x) :
    full k (splitLeg j x) = if j=k then x else 1 := by
  rw [full,splitLeg,List.map_map,List.prod_toFinset _ (Finset.nodup_toList _)
    |>.symm,Finset.toList_toFinset]
  by_cases ht : j=k
  · simp only [Function.comp_apply,part,ht,ite_true]
    exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  · simp [Function.comp_def,part,ht]

theorem full_factors (t : Triple) (j : Side) :
    full j (factors t)=limb t j := by
  rw [factors,full_add,full_add,split_full _ _ t.ha,split_full _ _ t.hb,split_full _ _ t.hc]
  cases j <;> simp [limb,select]

theorem split_weight (j : Side) (x : ℕ) :
    ((splitLeg j x).map fun e => height e.p).sum=height (radical x) := by
  rw [splitLeg,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    height,bits_radical,Finset.mul_sum]
  rfl

theorem all_weight (t : Triple) :
    ((factors t).map fun e => height e.p).sum=height t.R := by
  rw [factors,List.map_append,List.map_append,List.sum_append,List.sum_append,
    split_weight,split_weight,split_weight]
  unfold height
  rw [t.splitBits,mul_add,mul_add]

def chooseCol (s : Source) (j : Side) := select j s.a s.b s.c
def contribution (s : Source) (e : Atom) : ℤ := (chooseCol s e.side).get e.p e.m

theorem split_total (s : Source) (j : Side) (x : ℕ) :
    ((splitLeg j x).map fun e => (contribution s e:ℝ)*height e.p).sum =
      scale * (chooseCol s j).cost 0 x := by
  rw [splitLeg,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,Column.cost,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  simp [contribution,height];ring

theorem source_total (s : Source) (t : Triple) :
    ((factors t).map fun e => (contribution s e:ℝ)*height e.p).sum=scale*s.bill t := by
  rw [factors,List.map_append,List.map_append,List.sum_append,List.sum_append,
    split_total,split_total,split_total,Source.bill,mul_add,mul_add]
  rfl

end
end ABC3.Sieve
