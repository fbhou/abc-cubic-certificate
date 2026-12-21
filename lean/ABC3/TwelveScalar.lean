import ABC3.TwelveH
namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}

def flip (i : Label) : Label := (i.1,!i.2)
theorem sum_flip (i : Label) : index i+index (flip i)=12 := by revert i;decide +kernel

theorem follows_flip (hp : p.Prime) {q : ℕ} {i j : Label} :
    follows p q (flip i) (flip j) ↔ follows p q i j := by
  have a : index i+index (flip i) ≡ index j*q+index (flip j)*q [MOD conductor p] := by
    rw [sum_flip,← add_mul,sum_flip]
    have d := (conductor_spec hp).2.1
    exact (Nat.modEq_zero_iff_dvd.mpr d).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d q)).symm
  exact ⟨fun h => Nat.ModEq.add_right_cancel h a,fun h => Nat.ModEq.add_left_cancel h a⟩

/-- Sign change of the split axes from a lower embedding to the high one. -/
def aligned (p q j y : ℕ) (swap : Bool) :=
  follows p q (position j,false) (position y,swap)
instance alignedDec (p q j y : ℕ) (b : Bool) : Decidable (aligned p q j y b) :=
  followsDecidable _ _ _ _

theorem signed_follow (hp : p.Prime) (q j y : ℕ) (b d : Bool) :
    follows p q (position j,b) (position y,b ^^ d) ↔ aligned p q j y d := by
  cases b
  · simp [aligned]
  · simpa only [Bool.true_xor,Bool.not_false,flip,aligned] using (follows_flip (q:=q) (i:=(position j,false)) (j:=(position y,d)) hp)

def alignedAny (p q j y : ℕ) : Prop := aligned p q j y false ∨ aligned p q j y true
instance anyDec (p q j y : ℕ) : Decidable (alignedAny p q j y) := by unfold alignedAny;infer_instance

theorem aligned_unique (hp : p.Prime) (s j y : ℕ) :
    ¬(aligned p (p^s) j y false ∧ aligned p (p^s) j y true) :=
  fun h => sign_unique hp s (position j,false) (position y) h.symm

theorem aligned_pos {j y q : ℕ} (hj : j∈names) (hy : y∈names) :
    aligned p q j y false ↔ j ≡ y*q [MOD conductor p] := by
  change rep (position j) ≡ rep (position y)*q [MOD conductor p] ↔ _
  rw [rep_position hj,rep_position hy]

theorem aligned_neg {j y q : ℕ} (hp : p.Prime) (hj : j∈names) (hy : y∈names) :
    aligned p q j y true ↔ conductor p ∣ j+y*q := by
  change rep (position j) ≡ (12-rep (position y))*q [MOD conductor p] ↔ _
  rw [rep_position hj,rep_position hy,← Nat.modEq_zero_iff_dvd]
  have t : y≤12 := by have e := (rep_profile (position y)).2.1;rw [rep_position hy] at e;omega
  have h : (12-y)*q+y*q ≡ 0 [MOD conductor p] := by
    rw [← add_mul,Nat.sub_add_cancel t,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (conductor_spec hp).2.1 q
  exact ⟨fun l => (l.add_right _).trans h,
    fun l => Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (l.trans h.symm)⟩

theorem Profile.strip_name (B : Profile) (d : Strip) (h : d∈B.all) : d.j∈names :=
  (B.band_info d h).2.2.1

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  (H : Completion e.fields p v)


theorem separate_signs (i : Fin 2) (b : Bool) :
    ¬e.fields.pairedAt H.V 1 (i,b) (i,!b) := by
  have g := sign_unique H.V.prime 0 (i,b) i
  have h := paired_iff H (i,b) (i,!b) 0
  rw [pow_zero] at g h
  rw [h]
  intro a
  cases b
  · exact g ⟨a,follows_self _ _⟩
  · exact g ⟨follows_self _ _,a⟩

theorem one_link (s : ℕ) (i j : Label) (h : 0<s ∨ rep j.1 < rep i.1) :
    ABC3.Twelve.H.link H (e.localPi p) s i j =
      if follows p (p^s) i j then (contactSize p s:ℝ) else 0 := by
  rw [ABC3.Twelve.H.link]
  split
  next a =>
    have u : H.prior i ⟨j,s⟩ := ⟨by unfold Lag.earlier;dsimp;omega,a⟩
    have z : H.contact (e.localPi p) 0 s i j=contactSize p s := prior_upper H u
    rw [z,ite_eq_left ((paired_iff H i j s).mp a)]
  next a => rw [ite_eq_right (mt (paired_iff H i j s).mpr a)]

theorem links_eq (s : ℕ) {a b : Strip} (ha : a.j∈names) (hb : b.j∈names)
    (h : 0<s ∨ b.j<a.j) :
    ABC3.Twelve.H.links H (e.localPi p) s a b =
      if alignedAny p (p^s) a.j b.j then (contactSize p s:ℝ) else 0 := by
  have f (r u : Bool) := one_link H s (a.label r) (b.label u)
    (by simpa only [Strip.label,rep_position ha,rep_position hb] using h)
  unfold ABC3.Twelve.H.links
  rw [f,f,f,f]
  have u := aligned_unique H.V.prime s a.j b.j
  have a₁ : follows p (p^s) (a.label true) (b.label false) ↔ aligned p (p^s) a.j b.j true :=
    signed_follow H.V.prime _ _ _ true true
  have a₂ : follows p (p^s) (a.label true) (b.label true) ↔ aligned p (p^s) a.j b.j false :=
    signed_follow H.V.prime _ _ _ true false
  have a₃ : follows p (p^s) (a.label false) (b.label true) ↔ aligned p (p^s) a.j b.j true := Iff.rfl
  have a₄ : follows p (p^s) (a.label false) (b.label false) ↔ aligned p (p^s) a.j b.j false := Iff.rfl
  by_cases x : aligned p (p^s) a.j b.j false
  · have y : ¬aligned p (p^s) a.j b.j true := fun m => u ⟨x,m⟩
    simp [a₁,a₂,a₃,a₄,alignedAny,x,y]
  · by_cases y : aligned p (p^s) a.j b.j true <;> simp [a₁,a₂,a₃,a₄,alignedAny,x,y]

end Cover
end
end ABC3.Twelve

namespace ABC3.Twelve
open ABC3.Directed

def overlap (q : ℕ) (a b : Strip) : ℚ :=
  let l := max a.l (q*b.l)
  let h := min a.h (q*b.h)
  if l<h then 200/l-200/h else 0

def meeting (q : ℕ) (a b : Strip) :=
  let l := max a.l (q*b.l)
  let h := min a.h (q*b.h)
  if l<h then S * 200 * (h-l) * a.k * b.k / (l*h) + 1 else 0

/-- One pass over two lists of disjoint intervals. The endpoint that
comes first determines which strip to remove. -/
def mergeCost (q : ℕ) : ℕ → List Strip → List Strip → ℕ
  | 0, _, _ => 0
  | _, [], _ | _, _, [] => 0
  | n+1, a::as, b::bs => meeting q a b +
      if a.h ≤ q*b.h then mergeCost q n as (b::bs) else mergeCost q n (a::as) bs

def packedCost (q : ℕ) (A B : List Strip) := mergeCost q (A.length+B.length) A B

def disjoint (A : List Strip) :=
  (∀ a∈A, 0<a.l ∧ a.l < a.h) ∧ A.Pairwise (fun a b => a.h≤b.l)

namespace disjoint
variable {a : Strip} {A : List Strip}
theorem tail (h : disjoint (a::A)) : disjoint A :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp h.2).2⟩
theorem before (h : disjoint (a::A)) (b : Strip) (hb : b∈A) : a.h≤b.l :=
  (List.pairwise_cons.mp h.2).1 b hb
theorem pos (h : disjoint (a::A)) : 0<a.l := (h.1 _ List.mem_cons_self).1
end disjoint

end ABC3.Twelve

namespace ABC3.Twelve
open NumberField PrimeVal Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} {C : Fields E} {v : FinitePlace E}


theorem intersect_eq {a b : Strip} (ha : 0<a.l) (q : ℕ) :
    H.intersect q a b = (overlap q a b:ℝ) := by
  let l := max a.l (q*b.l)
  let h := min a.h (q*b.h)
  have l0 : 0<l := lt_of_lt_of_le ha (le_max_left _ _)
  have r : max a.lower (q*b.lower)=(l:ℝ)/200 := by
    unfold Strip.lower l
    rw [← mul_div_assoc,Nat.cast_max,Nat.cast_mul,max_div_div_right (by norm_num : (0:ℝ)≤200)]
  have e : min a.upper (q*b.upper)=(h:ℝ)/200 := by
    unfold Strip.upper h
    rw [← mul_div_assoc,Nat.cast_min,Nat.cast_mul,min_div_div_right (by norm_num : (0:ℝ)≤200)]
  have t : (l:ℝ)/200<h/200 ↔ l<h := by
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<200),Nat.cast_lt]
  unfold H.intersect overlap
  dsimp only
  rw [r,e]
  by_cases c : l<h
  · have h0 := l0.trans c
    rw [ite_eq_left (t.mpr c),ite_eq_left c,area.const (by positivity) (by positivity)]
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    change 1*(1/((l:ℝ)/200)-1/((h:ℝ)/200))=200/l-200/h
    rw [one_mul,one_div,one_div,inv_div,inv_div]
  · rw [ite_eq_right (mt t.mp c),ite_eq_right c];simp

def tally (p s : ℕ) (a b : Strip) :=
  if (0<s ∨ b.j<a.j) ∧ alignedAny p (p^s) a.j b.j then
    (contactSize p s:ℝ)*a.k*b.k*overlap (p^s) a b else 0

namespace Profile
def scalar (B : Profile) (p : ℕ) :=
  ((List.range 11).map fun s =>
   (B.all.map fun a =>
    (B.all.map fun b => tally p s a b).sum).sum).sum

def different (B : Profile) (p : ℕ) :=
  (B.all.map fun d => (((ram p-1:ℕ):ℝ)*delta p)*d.k*d.mass).sum

def localFee (B : Profile) (p : ℕ) := B.scalar p/2+B.different p/4
end Profile

namespace Cover
variable [IsGalois ℚ E] {t : Triple} {τ : Test} {e : Cover E t τ}
  (H : Completion e.fields p v)

theorem scalar_eq (B : Profile) :
    ABC3.Twelve.H.contacts H (e.localPi p) B.bands = B.scalar p := by
  rw [ABC3.Twelve.H.contacts,Profile.scalar,Profile.pieces]
  congr 1
  refine List.map_congr_left ?_
  intro s _
  congr 1
  refine List.map_congr_left ?_
  intro a ha
  congr 1
  refine List.map_congr_left ?_
  intro b hb
  by_cases h : 0<s ∨ b.j<a.j
  · rw [ite_eq_left h,links_eq H s (B.strip_name a ha) (B.strip_name b hb) h,
      intersect_eq (B.band_info a ha).1]
    unfold tally
    by_cases al : alignedAny p (p^s) a.j b.j <;> simp [h,al]
  · simp [h,tally]

theorem fee_eq (B : Profile) : ABC3.Twelve.H.contacts H (e.localPi p) B.bands/2 +
    ABC3.Twelve.H.different H (e.localPi p) B.bands/4=B.localFee p := by
  rw [scalar_eq H,ABC3.Twelve.H.different,Profile.pieces,Profile.localFee,Profile.different]
  simp only [different_eq H,Rat.cast_mul,Rat.cast_natCast,add_self_div_two]

end Cover
end
end ABC3.Twelve

