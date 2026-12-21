import ABC3.TwelvePolePaid
import ABC3.TwelveDirectory
namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section
variable {B : Profile} {p m : ℕ} {g : Region} {q R x : ℚ} {c v : ℤ} {di : Bool} {l : Leg}

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev rate := Profile.muHigh

theorem rate_bound (B : Profile) : (S:ℝ)*B.mu≤rate B := B.mu_range.2

theorem log_bound : (S:ℝ)*log 2 ≤ 6931471805599646 := by
  apply has_two.2.trans
  exact_mod_cast (show Directed.two.hi≤6931471805599646 by decide +kernel)

def priceOK (B : Profile) (R q : ℚ) (c v : ℤ) :=
  0≤R ∧ 0≤q ∧
    (rate B:ℚ)*R + (S:ℚ)*c/1000000 + 2*6931471805599646*q/12 ≤ v

instance priceDec : Decidable (priceOK B R q c v) := by unfold priceOK;infer_instance

def obligation (B : Profile) (R q : ℚ) (c : ℤ) :=
  B.mu*R + (c:ℝ)/1000000 + charge q

theorem affordable (h : priceOK B R q c v) :
    obligation B R q c ≤ (v:ℝ)/S := by
  obtain ⟨r0,q0,low⟩ := h
  have L := mul_le_mul_of_nonneg_right (rate_bound B) (Rat.cast_nonneg (K:=ℝ) |>.mpr r0)
  have W := mul_le_mul_of_nonneg_right log_bound (Rat.cast_nonneg (K:=ℝ) |>.mpr q0)
  have h' : (rate B:ℝ)*R + (S:ℝ)*c/1000000 + 2*6931471805599646*(q:ℝ)/12 ≤ v := by
    exact_mod_cast low
  rw [le_div_iff₀ Directed.positive,obligation,charge]
  push_cast
  linarith only [h',L,W]

theorem obligation_move (B : Profile) (R q a : ℚ) (c : ℤ) :
    obligation B (R+a) (q+a) c =
      obligation B R q c + a*(B.mu+2*log 2/12) := by
  unfold obligation charge
  push_cast
  ring

end
end ABC3.Twelve.FiniteCost
namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section
variable {B : Profile} {p m : ℕ} {g : Region} {q R x : ℚ} {c v : ℤ} {di : Bool} {l : Leg}

variable {M : Anchor} {clip : Bool} {s t a b r : ℚ} {more : Bool}

def raiseDepth (g : Region) (x : ℚ) : Region :=
  match g with
  | .shifted s t a b z => .shifted (s+x) (t+x) a b z
  | .pole s a b k => .pole (s+x) a b k
  | g => g

@[simp] theorem raiseDepth_zero (g : Region) : raiseDepth g 0=g := by cases g <;> simp [raiseDepth]

def increment (g : Region) (x : ℚ) : ℚ :=
  match g with
  | .shifted .. => x
  | _ => 0

@[simp] theorem increment_zero (g : Region) : increment g 0=0 := by cases g <;> rfl

def Paid (B : Profile) (p : ℕ) (g : Region) (R : ℚ) (c : ℤ) :=
  ∃ q : ℚ, 0≤q ∧ R-penalty p≤q ∧ q≤g.depth ∧ Enough B p g q (obligation B R q c)

instance fitDec : Decidable (M.Fits p di clip s t a b r) := by
  exact decidable_of_iff ((p=2 ∨ p=3) ∧ M.p=p ∧ fix M.d=step p ∧
    0<fix M.t ∧ 0≤r ∧ t=fix M.t+r ∧ fix (reach p di)≤s ∧ fix (slope p di)≤t ∧
    (a=fix M.loss1 ∧ b=fix M.loss2) ∧ fix M.d≤fix M.loss1 ∧ 2*fix M.loss1≤fix M.loss2 ∧
    (M.clipped → fix M.w+r=0 ∧ clip=true))
    ⟨fun ⟨d,e,f,g,h,i,j,k,l,m,n,o⟩ => ⟨d,e,f,g,h,i,j,k,l,m,n,o⟩,
     fun ⟨d,e,f,g,h,i,j,k,l,m,n,o⟩ => ⟨d,e,f,g,h,i,j,k,l,m,n,o⟩⟩

theorem Anchor.Fits.raiseDepth (h : M.Fits p di clip s t a b r)
    (u : 0≤x) (lim : M.clipped → x=0) :
    M.Fits p di clip (s+x) (t+x) a b (r+x) where
  small := h.small
  base := h.base
  step_eq := h.step_eq
  active := h.active
  change := add_nonneg h.change u
  start := by rw [h.start,add_assoc]
  power := h.power.trans (le_add_of_nonneg_right u)
  enough := h.enough.trans (le_add_of_nonneg_right u)
  losses := h.losses
  lower := h.lower
  order := h.order
  specialCase := fun e => by rw [lim e,add_zero];exact h.specialCase e

theorem Fixed.Fits.raiseDepth {f : Fixed} (h : f.Fits p g) (u : 0≤x) : f.Fits p (raiseDepth g x) := by
  cases g with
  | pole =>
    obtain ⟨e,z,d,k,b,c,r,s⟩ := h
    exact ⟨e,z,d,k,b.trans (le_add_of_nonneg_right u),c,by linarith,by linarith⟩
  | shifted => exact False.elim h.2.2.2
  | _ => exact h

theorem moving_paid (u : Moving (second B) di)
    (ok : u.body.gear.Fits p di clip s t a b r)
    (left : R-penalty p≤fix u.body.gear.w+r) (right : fix u.body.gear.w+r≤t)
    (cost : priceOK B (R-r) (fix u.body.gear.w) c u.body.price)
    (hx : 0≤x) (lim : u.body.gear.clipped → x=0) :
    Paid B p (.shifted (s+x) (t+x) a b clip) (R+x) c := by
  have h := ok.raiseDepth hx lim
  refine ⟨_,add_nonneg (fix_nn _) h.change,by linarith only [left],?_,
    (moving u (h.pays B)).weaken ?_⟩
  · change _ ≤ t+x;linarith only [right]
  · rw [show R+x=R-r+(r+x) by ring,obligation_move]
    exact add_le_add (affordable cost) le_rfl

theorem fixed_paid (f : Still (second B)) (h : f.body.spec.Fits p g)
    (left : R≤penalty p) (cost : priceOK B R 0 c f.body.price) (hx : 0≤x) :
    Paid B p (raiseDepth g x) (R+increment g x) c := by
  have w : increment g x=0 ∧ (raiseDepth g x).depth=0 := by
    cases g with
    | shifted => exact False.elim h.2.2.2
    | _ => exact ⟨rfl,rfl⟩
  rw [w.1,add_zero]
  exact ⟨0,le_rfl,sub_nonpos.mpr left,w.2.ge,(grants f ((h.raiseDepth hx).pays B)).weaken (affordable cost)⟩

end
end ABC3.Twelve.FiniteCost
namespace ABC3.Twelve.FiniteCost
open ABC3.Directed Real
noncomputable section
variable {B : Profile} {p m : ℕ} {g : Region} {q R x : ℚ} {c v : ℤ} {di : Bool} {l : Leg}

variable {more : Bool} {d : Option (Docket (second B))}

def covers (B : Profile) (p : ℕ) (g : Region) (R : ℚ) (c : ℤ) (more : Bool) :
    Option (Docket (second B)) → Bool
  | none => false
  | some (.fixed f) => decide (f.body.spec.Fits p g ∧ R≤penalty p ∧ priceOK B R 0 c f.body.price)
  | some (.active di u) =>
    match g with
    | .shifted s t a b clip =>
      let M := u.body.gear
      let r := t-fix M.t
      decide (M.Fits p di clip s t a b r ∧ R-penalty p≤fix M.w+r ∧ fix M.w+r≤t ∧
        priceOK B (R-r) (fix M.w) c u.body.price ∧ (M.clipped → more=false))
    | _ => false

theorem covers_sound (h : covers B p g R c more d)
    (hx : 0≤x) (lim : more=false → x=0) :
    Paid B p (raiseDepth g x) (R+increment g x) c := by
  cases d with
  | none => contradiction
  | some u =>
    cases u with
    | fixed f =>
      simp only [covers,decide_eq_true_eq] at h
      exact fixed_paid f h.1 h.2.1 h.2.2 hx
    | active di u =>
      cases g with
      | shifted =>
        simp only [covers,decide_eq_true_eq] at h
        obtain ⟨ok,a,b,c,w⟩ := h
        exact moving_paid u ok a b c hx (fun cl => lim (w cl))
      | _ => contradiction

def legIndex : Leg → ℕ
  | .act => 0
  | .pole => 1
  | .doubleAct => 2
  | .doublePole => 3

def covered (B : Profile) (p : ℕ) (l : Leg) (m : ℕ) : Bool :=
  covers B p (l.region p m) (l.weight*m) ((baseCol B l).get p m - deduction B p) (m=120)
    (Directory.pick (second B) p (legIndex l) m)

def coveredExtra (B : Profile) (p i : ℕ) := covers B p (.absent i) 0 (-deduction B p) false
  (Directory.pick (second B) p 4 i)

end
end ABC3.Twelve.FiniteCost

