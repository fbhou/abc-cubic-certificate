import ABC3.TwelveFunding

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section
variable {B : Profile} {p m : ℕ} {g : Region} {q R x : ℚ} {c v : ℤ} {di : Bool} {l : Leg}


theorem beyond (sp : special p) (l : Leg) (hm : 120≤m) :
    ∃ x : ℚ, 0≤x ∧ l.region p m=raiseDepth (l.region p 120) x ∧
      l.weight * m = l.weight * (120:ℕ) + increment (l.region p 120) x := by
  have np : ¬5≤p := by rcases sp with rfl|rfl <;> decide
  have a : m≠1 := by omega
  have b : m≠2 := by omega
  have c : ¬m≤2 := by omega
  have r : (120:ℚ)≤m := by exact_mod_cast hm
  have u : 0≤(m:ℚ)-120 := sub_nonneg.mpr r
  cases l with
  | act =>
    refine ⟨m-120,u,?_⟩
    by_cases h : p=2 <;>
      norm_num [Leg.region,Region.cyclic,np,h,a,b,Leg.weight,increment,raiseDepth] <;> ring
  | doubleAct =>
    refine ⟨(m-120)/2,by positivity,?_⟩
    by_cases pp : p=2 <;>
      norm_num [Leg.region,Region.both,np,c,a,pp,Leg.weight,increment,raiseDepth] <;> constructor <;> first | ring1 | constructor <;> ring
  | pole =>
    refine ⟨(m-120)/12,by positivity,?_⟩
    by_cases h : p=2 <;>
      norm_num [Leg.region,Region.atPole,np,h,Leg.weight,increment,raiseDepth] <;> ring
  | doublePole =>
    refine ⟨(m-120)/6,by positivity,?_⟩
    by_cases pp : p=2 <;>
      norm_num [Leg.region,Region.doublePole,a,b,pp,Region.atPole,np,Leg.weight,increment,raiseDepth] <;> ring

theorem cap (C : Column) (p m : ℕ) : C.get p (min m 120)=C.get p m := by
  simp only [Column.get,lookup,min_assoc,min_self]

def TableOk := ∀ B p, special p → ∀ l, (List.range 120).all (fun m => covered B p l (m+1))

theorem from_table (ok : TableOk) (sp : special p) (hm : 0<m) :
    Paid B p (l.region p m) (l.weight*m) ((baseCol B l).get p m - deduction B p) := by
  have h := List.all_eq_true.mp (ok B p sp l) (min m 120-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at h
  unfold covered at h
  rw [cap] at h
  by_cases k : 120≤m
  · rw [min_eq_right k] at h
    obtain ⟨x,x0,g,w⟩ := beyond sp l k
    rw [g,w]
    exact covers_sound h x0 (by simp)
  · rw [min_eq_left (le_of_not_ge k)] at h
    simpa only [raiseDepth_zero,increment_zero,add_zero] using
      (covers_sound h (x:=0) le_rfl (fun _ => rfl))

theorem local_occurs (ok : TableOk) (sp : special p) (hm : 0<m) :
    ∃ q, (Demand.occurs l m).localBounds B p (-(deduction B p:ℝ)/1000000) q := by
  obtain ⟨q,n,r,d,a⟩ := from_table (B:=B) (l:=l) ok sp hm
  refine ⟨q,request _ n ?_ (by simp) ?_⟩
  · exact r
  intro g hg
  change g=l.region p m at hg
  subst g
  refine ⟨d,a.weaken ?_⟩
  rw [localTarget,Demand.amount,Demand.coefficient,Demand.reference,obligation,Int.cast_sub]
  exact le_of_eq (by ring)

end
end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section
variable {B : Profile} {p m : ℕ} {g : Region} {q R x : ℚ} {c v : ℤ} {di : Bool} {l : Leg}

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def admissibleOrder (p i : ℕ) :=
  p=3 ∧ i=2

theorem order_ok (B : Profile) {i : ℕ} (h : admissibleOrder p i) : coveredExtra B p i := by
  rcases h with ⟨rfl,rfl⟩;cases B <;> decide +kernel

theorem absent_paid (B : Profile) {i : ℕ} (h : admissibleOrder p i) :
    Enough B p (.absent i) 0 (localTarget B .extra p 0 (-(deduction B p:ℝ)/1000000)) := by
  have g := order_ok B h
  unfold coveredExtra at g
  have w := covers_sound g (x:=0) le_rfl (fun _ => rfl)
  rw [raiseDepth_zero,increment_zero,add_zero] at w
  obtain ⟨q,a,_,d,e⟩ := w
  have z := le_antisymm (show q≤0 from d) a
  subst q
  simpa only [localTarget,Demand.amount,Demand.coefficient,Demand.reference,obligation,
    add_zero,Int.cast_neg,Int.cast_zero,zero_div] using e

theorem local_extra (sp : special p) : Demand.extra.localBounds B p (-(deduction B p:ℝ)/1000000) 0 := by
  refine ⟨le_rfl,?_,fun _ => rfl,?_⟩
  · rw [Demand.reference];rcases sp with rfl|rfl <;> norm_num [penalty,smallPrimes]
  rintro g ⟨i,rfl⟩
  refine ⟨le_rfl,?_⟩
  intro E _ _ _ t τ e shape v W w sec
  subst B
  have a : admissibleOrder p i := by
    rcases sec with ⟨_,_,_,_,h⟩|⟨hp,_⟩
    · have bound : ¬5≤p := by rcases sp with rfl|rfl <;> decide
      rw [ite_eq_right bound] at h
      exact h.1.2.2
    · cases hp
  obtain ⟨_,z⟩ := Cover.selection sec
  exact (absent_paid _ a).pays le_rfl z

end
end ABC3.Twelve.FiniteCost

