import ABC3.TwelveDyadic
import ABC3.TwelveEarlier

namespace ABC3.Twelve
open PrimeVal Period

/-- Common arithmetic data for a place, independent of the order strips.
In a shifted strip t is the distance to the chosen root, s the distance of
the twelfth power to 1. The last component records the extra integral bound
at depth one. In a flat strip a and b are absolute losses. -/
inductive Region where
  | shifted (s t b c : ℚ) (integral : Bool)
  | flat (s t a b content : ℚ)
  | pole (s a b content : ℚ)
  | absent (r : ℕ)
  deriving Repr,DecidableEq

namespace Region

def depth : Region → ℚ
  | shifted _ t _ _ _ => t
  | _ => 0

def content : Region → ℚ
  | pole _ _ _ k | flat _ _ _ _ k => k
  | _ => 0

def cyclic (p m : ℕ) : Region :=
  if p ≥ 5 then shifted m m 1 2 (m=1)
  else if p=2 then
    if m=1 then flat 1 (1/4) 1 3 0
    else if m=2 then shifted 2 (1/2) (1/2) (3/2) false
    else shifted m (m-2) (1/2) 1 false
  else if m=1 then flat 1 (1/3) (1/2) 1 0
  else shifted m (m-1) (1/2) 1 false

def both (p m : ℕ) : Region :=
  if p ≥ 5 then shifted (m/2) (m/2) 1 2 (m=2)
  else if p=2 then
    if m=1 then shifted (m/2+2) (3/4) (5/4) (13/4) false
    else shifted (m/2+2) (m/2) 1 3 false
  else if m ≤ 2 then flat (m/2) (m/2/p) (1+step p-m/2) (2*(1+step p-m/2)) 0
  else shifted (m/2) (m/2-1) (step p) (2*step p) false

def atPole (p m n : ℕ) : Region :=
  if p ≥ 5 then pole ((m:ℚ)/n) 1 2 0
  else if p=2 then pole ((m:ℚ)/n) 2 5 0
  else pole ((m:ℚ)/n) (3/2) 3 0

def doublePole (p m : ℕ) : Region :=
  if p=2 then
    if m=1 then flat 1 (1/4) 1 3 (1/12)
    else pole ((m-2)/6) 1 3 (1/6)
  else atPole p m 6

end Region

variable {E : Type} [Field E] {p : ℕ}

def Leg.region (l : Leg) (p m : ℕ) : Region :=
  match l with
  | .act => .cyclic p m
  | .doubleAct => .both p m
  | .pole => .atPole p m 12
  | .doublePole => .doublePole p m

def CoeffBound (V : PrimeVal E p) (F : Subfield E) (x : E) (s b c : ℚ) :=
  ∀ {R K : Type} [CommRing R] [Field K] {P : Slot R K}, ∀ L : Lift V P, L.Base F → L.D x s b c

def IntegralBound (V : PrimeVal E p) (F : Subfield E) (x : E) :=
  ∀ {R K : Type} [CommRing R] [Field K] {P : Slot R K}, ∀ L : Lift V P, L.Base F → L.J x

def ResidueOrder (V : PrimeVal E p) (x : E) (r : ℕ) : Prop :=
  V.At (1/p) ((x^conductor p)^r-1) ∧
    (r%2=0 → V.At (1/p) ((x^conductor p)^(r/2)+1)) ∧
    (p=3 ∧ r=2)

def Region.holds (V : PrimeVal E p) (F : Subfield E) (x w : E) : Region → Prop
  | .shifted s t b c clip =>
      V.ν (x^12-1) = s ∧ V.ν (x/w-1)=t ∧
      CoeffBound V F (x/w-1) t b c ∧ (clip → IntegralBound V F (x/w))
  | .flat s t a b _ =>
      V.ν (x^12-1) = s ∧ V.ν (x/w-1)=t ∧ CoeffBound V F (x/w) 0 a b
  | .pole s a b _ =>
      V.ν x = s ∧ CoeffBound V F x s a b
  | .absent r =>
      V.ν x = 0 ∧ V.ν (x^12-1) = 0 ∧
      (if p ≥ 5 then IntegralBound V F x else
        ResidueOrder V x r ∧ CoeffBound V F x 0 (step p) (2*step p))

def SectionAt (V : PrimeVal E p) (F : Subfield E) (X Y : E) (g : Region) (w : E) : Prop :=
  w^12=1 ∧ V.ν Y=g.content ∧ g.holds V F (X/Y) w

end ABC3.Twelve

namespace ABC3.Twelve
open PrimeVal Period
variable {E : Type} [Field E] {p n m : ℕ} {V : PrimeVal E p}
  {F : Subfield E} {x y z w : E} {t s a b c d v : ℚ}


theorem two_order (V : PrimeVal E p) :
    V.ν 2 = ((if p=2 then 1 else 0 : ℚ):WithTop ℚ) := by
  by_cases h : p=2
  · subst p;simpa using V.norm
  have u : ¬p∣2 := by
    intro a
    have := V.prime.two_le
    have := Nat.le_of_dvd (by decide) a
    omega
  simpa [h] using V.of_not_dvd u

theorem close_value (v : V.ν (x-1)=t) (ht : 0<t) : V.ν x=0 :=
  V.unit_of_near (by rw [v];exact_mod_cast ht) V.one

theorem close_power (v : V.ν (x-1)=t) (ht : 0<t) (hn : ¬p∣n) :
    V.ν (x^n-1)=t := (V.simple (by rw [v];exact_mod_cast ht) hn).trans v

theorem close_bound (hn : ¬p∣n) (v : V.ν (x-1)=t) (ht : 0<t) (hb : 0≤b) (hc : 2*b≤c)
    (j : CoeffBound V F (x^n-1) t b c) : CoeffBound V F (x-1) t b c := by
  intro R K _ _ P L B
  exact (j L B).close hn v ht hb hc

theorem scaled_power (y : E) (h : w^n=1) : (y/w)^n=y^n := by rw [div_pow,h,div_one]

theorem ordinary_shift (hz : IsPrimitiveRoot z 12) (hp : 5 ≤ p) (ht : 0<t)
    (v : V.ν (x^12-1)=t) (j : CoeffBound V F (x^12-1) t 1 2)
    (clip : Bool) (hj : clip → IntegralBound V F (x^12)) :
    ∃ w : E, w^12=1 ∧ (Region.shifted t t 1 2 clip).holds V F x w := by
  have hn : ¬p∣12 := (large_step hp).2.1 ▸ (conductor_spec V.prime).2.2
  obtain ⟨w,u,e⟩ := V.choose_tame hz (by decide) hn ht v
  refine ⟨w,u,v,e,close_bound hn e ht (by norm_num) (by norm_num) ?_,?_⟩
  · rwa [scaled_power x u]
  intro h R K _ _ P L B
  exact Lift.J.regular (by rw [scaled_power x u];exact hj h L B) (V.abs_unit hn)
    (close_value e ht) (by decide)

theorem bad_deep (hp : p=3) (hv : V.ν 2=v)
    (ht : 0<t) (eq : 1+t=branch p t) (hv' : v ≤ t) (dist : V.ν (x-1)=t)
    (j : CoeffBound V F (x^12-1) (1+t) (step p) (2*step p)) :
    CoeffBound V F (x-1) t (step p) (2*step p) := by
  have h := (conductor_spec V.prime).2.2
  have d := (ram_spec V.prime).2.2.1.le
  have k : 1+t ≤ p*t := by rw [branch_min V.prime] at eq; exact eq.le.trans (min_le_left _ _)
  apply close_bound h dist ht d le_rfl
  intro R K _ _ P L B
  have g := j L B
  rw [← (show conductor p * p=12 by subst p;decide),pow_mul] at g
  exact Lift.D.deep_wild (.inr (.inl hp)) hv B.p_jet g (close_power dist ht h) ht k d hv'

theorem bad_shallow (hp : p=3) (hv : V.ν 2=v) (hv' : 0≤v)
    (ht : 0<t) (hs : s ≤ 1) (dist : V.ν (x-1)=t) (k : s ≤ p*t)
    (j : CoeffBound V F (x^12-1) s (step p) (2*step p)) :
    CoeffBound V F x 0 (1+step p-s) (2*(1+step p-s)+v) := by
  have h := (conductor_spec V.prime).2.2
  have d := (ram_spec V.prime).2.2.1.le
  have hn : 2 ≤ conductor p := (conductor_spec V.prime).1.le
  intro R K _ _ P L B
  have g := j L B
  rw [← (show conductor p * p=12 by subst p;decide),pow_mul] at g
  have b := Lift.D.shallow_wild (.inr (.inl hp)) hv B.p_jet g (close_power dist ht h) ht hs k d hv'
  apply Lift.D.simple_root hn h _ (V.unit (close_value dist ht)) (by linarith) (by linarith)
  rwa [mul_zero]

theorem bad_choice (hz : IsPrimitiveRoot z 12) (hp : p=3) (hs : 0<s)
    (v : V.ν (x^12-1)=s) : ∃ w : E, w^12=1 ∧ ∃ t : ℚ, 0<t ∧ V.ν (x/w-1)=t ∧ s=branch p t := by
  have hn := (conductor_spec V.prime)
  have e := (show conductor p * p=12 by subst p;decide)
  rw [← e] at hz v ⊢
  exact V.choose_wild hz (by omega) hn.2.2 hs v

theorem wild_flat (hz : IsPrimitiveRoot z 12) (hp : p=3) (hs : 0<s)
    (le : s ≤ 1) (v : V.ν (x^12-1)=s) (j : CoeffBound V F (x^12-1) s (step p) (2*step p)) :
    ∃ w : E, w^12=1 ∧ (Region.flat s (s/p)
      (1+step p-s) (2*(1+step p-s)+(if p=2 then 1 else 0)) a).holds V F x w := by
  obtain ⟨w,u,t,ht,e,hb⟩ := bad_choice hz hp hs v
  have q := shallow V.prime hb (by linarith [cut_pos V.prime])
  have k : s ≤ p*t := by rw [branch_min V.prime] at hb; exact hb.le.trans (min_le_left _ _)
  refine ⟨w,u,v,e.trans (congrArg _ q),bad_shallow hp (two_order V)
    (by split <;> norm_num) ht le e k ?_⟩
  rwa [scaled_power x u]

theorem wild_shift (hz : IsPrimitiveRoot z 12) (hp : p=3)
    (le : 1+step p ≤ s) (v : V.ν (x^12-1)=s)
    (j : CoeffBound V F (x^12-1) s (step p) (2*step p)) (clip : Bool)
    (hj : clip → ∀ w : E, w^12=1 → V.ν (x/w-1)=((s-1:ℚ):WithTop ℚ) → IntegralBound V F (x/w)) :
    ∃ w : E, w^12=1 ∧ (Region.shifted s (s-1) (step p) (2*step p) clip).holds V F x w := by
  have pos : 0 < s := by linarith [(ram_spec V.prime).2.2.1]
  obtain ⟨w,u,t,ht,e,hb⟩ := bad_choice hz hp pos v
  have q := deep V.prime hb (by subst p;norm_num [step,ram,cut] at le ⊢;exact le)
  subst t
  refine ⟨w,u,v,e,bad_deep hp (two_order V) ht (by rwa [add_sub_cancel]) ?_ e ?_,
    fun h => hj h w u e⟩
  · split
    next h => omega
    next => exact ht.le
  · rwa [scaled_power x u,add_sub_cancel]

end ABC3.Twelve

