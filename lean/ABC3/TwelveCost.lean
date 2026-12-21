import ABC3.TwelveTransfer
namespace ABC3.Twelve
open ABC3.Directed
noncomputable section
variable {a b : Strip} {q n : ℕ} {A B : List Strip}

def rectangle (q : ℕ) (a b : Strip) : ℝ := (a.k:ℝ)*b.k*overlap q a b
def block (q : ℕ) (A B : List Strip) : ℝ :=
  (A.map (fun a => (B.map (rectangle q a)).sum)).sum

theorem div_upper (r : ℕ) {d : ℕ} (hd : 0<d) :
    (r:ℝ)/d ≤ (↑(r/d:ℕ):ℝ)+1 := (Logarithms.floor_pair r d hd).2

theorem meet_bound (q : ℕ) (ha : 0<a.l) (b : Strip) :
    S*rectangle q a b ≤ meeting q a b := by
  let l := max a.l (q*b.l)
  let h := min a.h (q*b.h)
  have hl : 0<l := ha.trans_le (le_max_left _ _)
  unfold rectangle overlap meeting
  dsimp only
  by_cases t : l<h
  · rw [ite_eq_left t,ite_eq_left t,Nat.cast_add,Nat.cast_one]
    apply le_trans _ (div_upper _ (Nat.mul_pos hl (hl.trans t)))
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    change S*((a.k:ℝ)*b.k*(200/l-200/h)) ≤
      (↑(S*200*(h-l)*a.k*b.k:ℕ):ℝ)/↑(l*h:ℕ)
    have ht := hl.trans t
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub t.le,Nat.cast_mul,Nat.cast_mul]
    push_cast
    field_simp
    exact le_of_eq (by ring)
  · rw [ite_eq_right t,ite_eq_right t];simp

theorem miss_left (h : a.h ≤ q*b.l) : rectangle q a b=0 := by
  have e : ¬max a.l (q*b.l)<min a.h (q*b.h) :=
    not_lt.mpr ((min_le_left _ _).trans (h.trans (le_max_right _ _)))
  simp [rectangle,overlap,e]

theorem miss_right (h : q*b.h≤a.l) : rectangle q a b=0 := by
  have e : ¬max a.l (q*b.l)<min a.h (q*b.h) :=
    not_lt.mpr ((min_le_right _ _).trans (h.trans (le_max_left _ _)))
  simp [rectangle,overlap,e]

theorem block_left (ha : disjoint (b::B)) (h : a.h ≤ q*b.h) :
    block q (a::A) (b::B) = rectangle q a b + block q A (b::B) := by
  have z : (B.map (rectangle q a)).sum=0 := by
    have e : B.map (rectangle q a) = B.map (fun _ => (0:ℝ)) :=
      List.map_congr_left (fun x hx => miss_left (h.trans (Nat.mul_le_mul_left q (ha.before x hx))))
    rw [e];simp
  simp only [block,List.map_cons,List.sum_cons,z,add_zero]

theorem block_right (hb : disjoint (a::A)) (h : q*b.h≤a.h) :
    block q (a::A) (b::B) = rectangle q a b + block q (a::A) B := by
  have z : block q A (b::B) = block q A B := by
    unfold block
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [List.map_cons,List.sum_cons,miss_right (h.trans (hb.before x hx)),zero_add]
  change ((b::B).map (rectangle q a)).sum + block q A (b::B) =
    _ + ((B.map (rectangle q a)).sum + block q A B)
  rw [List.map_cons,List.sum_cons,z,add_assoc]

theorem sweep (q : ℕ) (ha : disjoint A) (hb : disjoint B) (k : A.length+B.length≤n) :
    S*block q A B ≤ mergeCost q n A B := by
  induction n generalizing A B with
  | zero =>
    have h : A=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h];simp [mergeCost,block]
  | succ n ih =>
    cases A with
    | nil => simp [mergeCost,block]
    | cons a A =>
      cases B with
      | nil => simp [mergeCost,block]
      | cons b B =>
        simp only [List.length_cons] at k
        rw [mergeCost,Nat.cast_add]
        split
        next h =>
          rw [block_left hb h,mul_add]
          exact add_le_add (meet_bound q ha.pos b) (ih ha.tail hb (by simp;omega))
        next h =>
          rw [block_right ha (by omega),mul_add]
          exact add_le_add (meet_bound q ha.pos b) (ih ha hb.tail (by simp;omega))

theorem packed_bound (q : ℕ) (ha : disjoint A) (hb : disjoint B) :
    S*block q A B ≤ packedCost q A B := sweep q ha hb le_rfl

end
end ABC3.Twelve

namespace ABC3.Twelve
open ABC3.Directed
namespace Profile

def carriers := [1,5]

def modulus := conductor
def multiplicity := ram
def coeffAt (p s : ℕ) : ℕ := if p=2 ∧ s=0 then 2 else 1
def diagCoeff (p : ℕ) := (multiplicity p-1)*coeffAt p 0

def matchCost (p s j y : ℕ) : Bool :=
  let m := modulus p
  let u := y*p^s
  decide ((0<s ∨ y<j) ∧ (j%m=u%m ∨ (j+u)%m=0))

def runCost (P : Profile) (p s : ℕ) : ℕ :=
  let q := p^s
  if 72 ≤ q ∨ (s=0 ∧ 5≤p) then 0
  else (carriers.map fun j =>
    (carriers.map fun y => if matchCost p s j y then packedCost q (P.bands j) (P.bands y)
      else 0).sum).sum

def allCost (P : Profile) (p : ℕ) := ((List.range 11).map (fun s => coeffAt p s * P.runCost p s)).sum
def diagCost (P : Profile) := (P.all.map fun a => meeting 1 a a).sum
def paidCost (P : Profile) (p : ℕ) :=
  let e := multiplicity p
  (2*P.allCost p + diagCoeff p*P.diagCost)/(4*e)+1

theorem diag_bound (P : Profile) :
    S*(P.all.map (fun a => (a.k:ℝ)*a.mass)).sum ≤ P.diagCost := by
  rw [← List.sum_map_mul_left,diagCost,Nat.cast_list_sum,List.map_map]
  apply List.sum_le_sum
  intro a ha
  obtain ⟨l,h,_⟩ := P.band_info a ha
  have e : rectangle 1 a a = (a.k:ℝ)*a.mass := by
    unfold rectangle overlap Strip.mass
    simp only [one_mul,max_self,min_self,ite_eq_left h,Rat.cast_sub,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast]
    ring
  rw [← e]
  exact meet_bound 1 l a

theorem count_nonzero (p : ℕ) : 0<multiplicity p := by unfold multiplicity ram;split_ifs <;> decide

theorem cover_fees (P : Profile) (p : ℕ) (x y : ℝ)
    (x0 : (multiplicity p:ℝ)*(S*x) ≤ P.allCost p)
    (y0 : (multiplicity p:ℝ)*(S*y) ≤ (diagCoeff p:ℝ)*P.diagCost) :
    S*(x/2+y/4) ≤ P.paidCost p := by
  have a := count_nonzero p
  have b : 0<4*multiplicity p := by positivity
  rw [paidCost,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (div_upper _ b)
  rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  norm_num
  linarith only [x0,y0]

theorem overlap_above {a b : Strip} {q : ℕ} (ha : a.h≤14400) (hb : 200≤b.l) (hq : 72≤q) :
    rectangle q a b=0 := by
  have m : 72*200 ≤ q*b.l := Nat.mul_le_mul hq hb
  exact miss_left (by omega)

end Profile
end ABC3.Twelve

namespace ABC3.Twelve
open ABC3.Directed
noncomputable section

theorem sum_empty {α : Type} {l : List α} {f : α → ℝ}
    (h : ∀ a∈l, f a=0) : (l.map f).sum=0 := by
  rw [show l.map f=l.map (fun _ => (0:ℝ)) from List.map_congr_left h]
  simp

theorem sum_flatten {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum=(l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem swap_sum {α β : Type} (A : List α) (B : List β) (f : α → β → ℝ) :
    (A.map fun a => (B.map (f a)).sum).sum =
    (B.map fun b => (A.map fun a => f a b).sum).sum := by
  induction A with
  | nil => simp
  | cons x A ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

namespace Profile
variable {P : Profile} {j s p : ℕ} {a : Strip}

set_option maxRecDepth 4096 in
theorem schedule_range (hj : j∈carriers) (h : a∈P.bands j) :
    a.j=j ∧ 200≤a.l ∧ a.l<a.h ∧ a.h≤14400 := by
  have k : (P.bands j).all (fun d => decide (d.j=j ∧ 200≤d.l ∧ d.l<d.h ∧ d.h≤14400)) := by
    simp only [carriers,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> cases P <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp k _ h)

theorem disjoint_bands (P : Profile) (hj : j∈carriers) : disjoint (P.bands j) := by
  refine ⟨?_,P.adjacent_order j hj⟩
  intro x hx
  have := schedule_range hj hx
  omega

theorem no_zero {y : ℕ} (hp : 5≤p) (hj : j∈carriers) (hy : y∈carriers) :
    matchCost p 0 j y=false := by
  simp only [carriers,List.mem_cons,List.not_mem_nil,or_false] at hj hy
  simp only [matchCost,pow_zero,mul_one,modulus,conductor,ite_eq_right (show p≠2 by omega),
    ite_eq_right (show p≠3 by omega)]
  rcases hj with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

def fullCost (P : Profile) (p s : ℕ) :=
  (P.all.map fun a => (P.all.map fun b =>
    if matchCost p s a.j b.j then rectangle (p^s) a b else (0:ℝ)).sum).sum

theorem grouped (P : Profile) (p s : ℕ) :
    P.fullCost p s = (carriers.map fun j => (carriers.map fun y =>
      if matchCost p s j y then block (p^s) (P.bands j) (P.bands y) else 0).sum).sum := by
  unfold fullCost
  change ((carriers.flatMap P.bands).map (fun a =>
    ((carriers.flatMap P.bands).map (fun b =>
      if matchCost p s a.j b.j then rectangle (p^s) a b else (0:ℝ))).sum)).sum=_
  rw [sum_flatten]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [sum_flatten]
  rw [swap_sum]
  congr 1
  apply List.map_congr_left
  intro y hy
  by_cases t : matchCost p s j y
  · rw [ite_eq_left t,block]
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    apply List.map_congr_left
    intro b hb
    rw [(schedule_range hj ha).1,(schedule_range hy hb).1,ite_eq_left t]
  · rw [ite_eq_right t]
    apply sum_empty
    intro a ha
    apply sum_empty
    intro b hb
    rw [(schedule_range hj ha).1,(schedule_range hy hb).1,ite_eq_right t]

theorem cost_skip (P : Profile) (stop : 72≤p^s ∨ (s=0 ∧ 5≤p)) :
    P.fullCost p s=0 := by
  rw [grouped]
  apply sum_empty
  intro j hj
  apply sum_empty
  intro y hy
  rcases stop with big|⟨rfl,hp⟩
  · split
    · apply sum_empty
      intro a ha
      apply sum_empty
      intro b hb
      exact overlap_above (schedule_range hj ha).2.2.2 (schedule_range hy hb).2.1 big
    · rfl
  · rw [no_zero hp hj hy];rfl

theorem run_bound (P : Profile) (p s : ℕ) :
    S*P.fullCost p s ≤ P.runCost p s := by
  rw [runCost]
  split
  next h => simp [cost_skip P h]
  next =>
    rw [grouped,← List.sum_map_mul_left,Nat.cast_list_sum,List.map_map]
    apply List.sum_le_sum
    intro j hj
    dsimp only [Function.comp_apply]
    rw [← List.sum_map_mul_left,Nat.cast_list_sum,List.map_map]
    apply List.sum_le_sum
    intro y hy
    dsimp only [Function.comp_apply]
    split
    · exact packed_bound _ (disjoint_bands P hj) (disjoint_bands P hy)
    · simp

theorem all_bound (P : Profile) (p : ℕ) :
    S*((List.range 11).map (fun s => (coeffAt p s:ℝ)*P.fullCost p s)).sum ≤ P.allCost p := by
  rw [← List.sum_map_mul_left,allCost,Nat.cast_list_sum,List.map_map]
  apply List.sum_le_sum
  intro s _
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (run_bound P p s) (by positivity)

end Profile
end
end ABC3.Twelve

namespace ABC3.Twelve.Profile
open ABC3.Directed
noncomputable section

def sumBlocks (P : Profile) (p : ℕ) :=
  ((List.range 11).map (fun s => (coeffAt p s:ℝ)*P.fullCost p s)).sum

def sumDiag (P : Profile) :=
  (P.all.map (fun a => (a.k:ℝ)*a.mass)).sum

def exactCost (P : Profile) (p : ℕ) :=
  (1/(multiplicity p:ℝ) * P.sumBlocks p)/2 +
  ((diagCoeff p:ℝ)*(1/(multiplicity p:ℝ))*P.sumDiag)/4

theorem upperCost (P : Profile) (p : ℕ) : S*P.exactCost p ≤ P.paidCost p := by
  have nz : (multiplicity p:ℝ) ≠ 0 := by exact_mod_cast (count_nonzero p).ne'
  rw [exactCost]
  apply cover_fees
  · rw [show (multiplicity p:ℝ) * (S*(1/(multiplicity p:ℝ)*P.sumBlocks p))=S*P.sumBlocks p
      by field_simp]
    exact P.all_bound p
  · rw [show (multiplicity p:ℝ) * (S*((diagCoeff p:ℝ)*(1/(multiplicity p:ℝ))*P.sumDiag))=
      (diagCoeff p:ℝ)*(S*P.sumDiag) by field_simp]
    exact mul_le_mul_of_nonneg_left P.diag_bound (by positivity)

theorem beyond (P : Profile) {p : ℕ} (hp : 72≤p) : P.exactCost p=0 := by
  have e : P.sumBlocks p=0 := by
    apply sum_empty
    intro s _
    refine mul_eq_zero_of_right _ ?_
    apply cost_skip
    by_cases h : s=0
    · exact .inr ⟨h,by omega⟩
    · exact .inl (hp.trans (Nat.le_self_pow h _))
  have m : multiplicity p=1 := by unfold multiplicity ram;split_ifs <;> omega
  simp [exactCost,e,m,diagCoeff]

end
end ABC3.Twelve.Profile

namespace ABC3.Twelve.Profile
open ABC3.Directed
noncomputable section
variable {p : ℕ}

theorem matches_eq {j y : ℕ} (hp : p.Prime) (hj : j∈names) (hy : y∈names) (s : ℕ) :
    matchCost p s j y ↔ (0<s ∨ y<j) ∧ alignedAny p (p^s) j y := by
  rw [alignedAny,aligned_pos hj hy,aligned_neg hp hj hy,Nat.dvd_iff_mod_eq_zero]
  exact decide_eq_true_iff

theorem exact_coefficient (p s : ℕ) :
    (contactSize p s : ℝ) = 1/(multiplicity p:ℝ)*coeffAt p s := by
  by_cases h : p=2
  · subst p
    by_cases e : s=0 <;> norm_num [contactSize,e,step,delta,multiplicity,ram,coeffAt]
  · simp [contactSize,delta,step,multiplicity,h,coeffAt]

theorem summand (hp : p.Prime) {a b : Strip} (ha : a.j∈names) (hb : b.j∈names)
    (s : ℕ) : tally p s a b = (1/(multiplicity p:ℝ))*coeffAt p s *
      (if matchCost p s a.j b.j then rectangle (p^s) a b else 0) := by
  have m := exact_coefficient p s
  rw [tally]
  by_cases h : matchCost p s a.j b.j
  · rw [ite_eq_left h,ite_eq_left ((matches_eq hp ha hb s).mp h),rectangle,m];ring
  · rw [ite_eq_right h,ite_eq_right (mt (matches_eq hp ha hb s).mpr h),mul_zero]

theorem scalar_group (P : Profile) (hp : p.Prime) :
    P.scalar p=(1/(multiplicity p:ℝ))*P.sumBlocks p := by
  rw [scalar,sumBlocks,← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left ?_
  intro s _
  rw [← mul_assoc,fullCost,← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left ?_
  intro a ha
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left (fun b hb => summand hp (P.strip_name _ ha) (P.strip_name _ hb) s)

theorem different_group (P : Profile) (p : ℕ) :
    P.different p=((diagCoeff p:ℝ)*(1/(multiplicity p:ℝ)))*P.sumDiag := by
  rw [different,sumDiag,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro d _
  have e : (delta p:ℝ)=1/(multiplicity p:ℝ)*coeffAt p 0 := by simpa [contactSize] using exact_coefficient p 0
  rw [e,diagCoeff,Nat.cast_mul,multiplicity];ring

theorem cost_eq (P : Profile) (hp : p.Prime) :
    P.localFee p=P.exactCost p := by
  rw [localFee,scalar_group P hp,different_group,exactCost]

end
end ABC3.Twelve.Profile

namespace ABC3.Twelve.Profile
open ABC3.Directed Real

def chargeAt (P : Profile) (p : ℕ) : ℤ :=
  if p.Prime then (mulRat (logQ p 1) (P.paidCost p) S).hi else 0

def segmentCost (P : Profile) (base count : ℕ) :=
  ((List.range' base count).map P.chargeAt).sum

theorem join (P : Profile) (a b c : ℕ) :
    P.segmentCost a b + P.segmentCost (a+b) c=P.segmentCost a (b+c) := by
  rw [segmentCost,segmentCost,segmentCost,← List.sum_append,← List.map_append]
  simp

theorem scalar_log (P : Profile) (p : ℕ) :
    (if p.Prime then S*(log p*P.exactCost p) else (0:ℝ)) ≤ P.chargeAt p := by
  unfold chargeAt
  split
  next h =>
    have u := log_nonneg (by exact_mod_cast h.pos : (1:ℝ) ≤ p)
    have r : (logQ p 1).has (log p) := by simpa using has_logQ h.pos (show 0<1 by decide)
    apply le_trans _ (r.mulRat (P.paidCost p) (show 0<S by norm_num [S,Logarithms.scale])).2
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ ABC3.Directed.positive.ne']
    have a := mul_le_mul_of_nonneg_right (P.upperCost p) u
    linarith only [a]
  next => simp

theorem segment_upper (P : Profile) :
    S*(∑ p∈(Finset.range 73).filter Nat.Prime, log p*P.exactCost p) ≤
      P.segmentCost 0 73 := by
  rw [Finset.mul_sum,Finset.sum_filter,← List.toFinset_range,
      List.sum_toFinset _ List.nodup_range,segmentCost,Int.cast_list_sum,List.map_map,
      ← List.range_eq_range']
  apply List.sum_le_sum
  exact fun i _ => scalar_log P i

theorem append_charge {P : Profile} {a b : ℤ} (m n : ℕ)
    (x : P.segmentCost 0 m ≤ a) (y : P.segmentCost m n ≤ b) :
    P.segmentCost 0 (m+n) ≤ a+b := by
  rw [← join P 0,zero_add]
  exact add_le_add x y

def scalarLimit : Profile → ℤ
 | first => 14770987000000000
 | second => 15872505000000000

def bonusLimit : Profile → ℤ
 | first => 5604608000000000
 | second => 4203885000000000

end ABC3.Twelve.Profile

namespace ABC3.Twelve.Profile
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
theorem paidGlobal (P : Profile) : P.segmentCost 0 73 ≤ P.scalarLimit := by cases P <;> decide +kernel
end ABC3.Twelve.Profile
