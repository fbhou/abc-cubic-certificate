import ABC3.Charts

namespace ABC3.Period
def amount (n : ℕ) (r : ℕ → ℚ) : ℚ :=
  if n = 1 then r 0 else if n = 2 then r 0+r 1 else r 0+r 1+r 2

def loss (n : ℕ) (b c α : ℚ) : ℚ :=
  if n = 1 then 0 else if n = 2 then min 0 (b+α)
  else min (min 0 b) (min (2*b+α) (c+α))

def relativeLoss (n : ℕ) (v t u : ℚ) : ℚ :=
  if n = 1 then 0 else if n = 2 then min 0 (v-t) else min 0 (v-u)

def Normal (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ 3

theorem cases_order {n : ℕ} (h : Normal n) : n = 1 ∨ n = 2 ∨ n = 3 := by
  unfold Normal at h; omega

namespace Slot
variable {R K : Type} [CommRing R] [Field K]
def Reads (P : Slot R K) (pre : R → R → Prop) (f g : R) (n : ℕ) (s : ℕ → ℚ) : Prop :=
  ∀ j < n, ∃ X Y, pre X Y ∧ P.Entry f g X Y j (s j)

def Depth (P : Slot R K) (pre : R → R → Prop) (f g : R) (α : ℚ) : Prop :=
  ∀ X Y, X ∈ P.S → Y ∈ P.S → pre X Y → P.θ (f*X+g*Y) = 0 → P.At α Y

variable {P : Slot R K} {f g y : R} {pre : R → R → Prop}
  {a b c α q t δ : ℚ} {s : ℕ → ℚ} {n : ℕ}

theorem depth_zero (P : Slot R K) (pre : R → R → Prop) (f g : R) :
    P.Depth pre f g 0 := fun _ _ _ h _ _ => integral_at h

theorem Reads.symm (p : P.Reads pre f g n s) :
    P.Reads (fun X Y => pre Y X) g f n s := by
  intro j hj
  obtain ⟨X,Y,h,e⟩ := p j hj
  exact ⟨Y,X,h,e.symm⟩

theorem Reads.first (p : P.Reads pre f g n s) (hn : 0 < n)
    (hf : P.At a f) (hg : P.At b g) : min a b ≤ s 0 := by
  obtain ⟨X,Y,_,e⟩ := p 0 hn
  exact e.first (by simpa only [add_zero] using hf.mul (integral_at e.1))
    (by simpa only [add_zero] using hg.mul (integral_at e.2.1))

theorem Reads.bound (r : P.Reads pre f g n s) (hn : Normal n) (h : P.Full)
    (hf : P.ord f = q) (eq : P.η^3 ∣ g-f*y) (hy : P.Jet y 0 b c)
    (ha : 0 ≤ α) (hd : P.Depth pre f g α) (first : q + δ ≤ s 0) :
    (n:ℚ)*q + δ + loss n b c α ≤ amount n s := by
  have reading : ∀ j < n, P.Read y j α (s j - q) := by
    intro j hj
    obtain ⟨X,Y,hp,e⟩ := r j hj
    exact Entry.normalize h hf eq e (hj.trans_le hn.2)
      (fun hpos => hd X Y e.1 e.2.1 hp (e.zero hpos))
  rcases cases_order hn with e|e|e <;> subst n
  · norm_num [loss,amount]; exact first
  · have hh := second_read hy (reading 1 (by decide))
    norm_num [loss,amount]; linarith
  · have hh := third_read hy ha (reading 1 (by decide)) (reading 2 (by decide))
    norm_num [loss,amount]; linarith

theorem Reads.single (r : P.Reads pre f g n s) (hn : Normal n) (h : P.Full)
    (hf : P.ord f = q) (eq : P.η^3 ∣ g-f*y) (hy : P.Jet y 0 b c)
    (hg : P.At q g) : (n:ℚ)*q + loss n b c 0 ≤ amount n s := by
  have first := r.first hn.1 (show P.At q f from hf.ge) hg
  rw [min_self] at first
  simpa only [add_zero] using r.bound hn h hf eq hy le_rfl (P.depth_zero _ _ _) (δ:=0) (by simpa)

theorem relative (hn : Normal n) {v u : ℚ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hu : 2*t ≤ u) :
    relativeLoss n v t u = loss n (v-t) (v-u) 0 := by
  rcases cases_order hn with e|e|e <;> subst n
  · rfl
  · simp [relativeLoss,loss]
  · have h1 : v-u ≤ 2*(v-t) := by linarith
    have h2 : v-u ≤ v-t := by linarith
    simp only [relativeLoss,loss,OfNat.ofNat_ne_one,show ¬(3:ℕ)=2 by decide,
      ite_false,add_zero,min_eq_right h1]
    rw [min_assoc,min_eq_right h2]

theorem central (hn : Normal n) (h2 : 2 ≤ n) {v u : ℚ}
    (hv : 0 ≤ v) (ha : 0 ≤ α) (ht : v+α ≤ t) (hu : 2*t ≤ u) :
    relativeLoss n v t u + α = loss n (v-t) (v-u) α := by
  have h1 : v-u+α ≤ 2*(v-t)+α := by linarith
  have h3 : v-u+α ≤ v-t := by linarith
  rcases cases_order hn with e|e|e <;> subst n
  · omega
  · norm_num [relativeLoss,loss,min_eq_right (by linarith : v-t ≤ 0),
      min_eq_right (by linarith : v-t+α ≤ 0)]
  · norm_num [relativeLoss,loss,min_eq_right (by linarith : v-t ≤ 0),
      min_eq_right (by linarith : v-u ≤ 0), min_eq_right h1,min_eq_right h3]


theorem At.invLift (h : P.ord y = t) :
    ∃ v, P.Fil (-t) v ∧ P.θ (y*v) = 1 := by
  have ne := theta_ne h
  have e : P.v (P.θ (P.T t) * (P.θ y)⁻¹) = 0 := by
    rw [P.v.map_mul, P.shift,P.v.map_inv,show P.v (P.θ y) = (t:WithTop ℚ) from h,
      show -(t:WithTop ℚ) = ((-t:ℚ) : WithTop ℚ) by rfl,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero]
  obtain ⟨c,hc,hθ⟩ := P.onto _ e.ge
  refine ⟨_, (P.fil_bracket (-t)).right hc,?_⟩
  rw [map_mul,map_mul,hθ,← mul_assoc (P.θ (P.T (-t))),← map_mul,← P.Tadd,
      neg_add_cancel,P.Tzero,map_one,one_mul,mul_inv_cancel₀ ne]

/-- Inverting the normalized chart requires no assumption that an arbitrary
lift of a unit is a unit. A reciprocal modulo the third kernel power suffices. -/
theorem Jet.reciprocal {u : ℚ} (ht : 0 ≤ t) (hu : 2*t ≤ u)
    (h : P.Jet y a (a-t) (a-u)) (val : P.ord y = a) :
    ∃ z, P.Jet z (-a) (-a-t) (-a-u) ∧ P.η^3 ∣ 1-y*z := by
  obtain ⟨v,hv,one⟩ := At.invLift val
  obtain ⟨A,B,C,D,hA,hB,hC,eq⟩ := h
  have he : P.Fil 0 (1-A*v) := (P.fil_zero.mpr P.S.one_mem).sub
    (by simpa only [add_neg_cancel] using hA.mul hv)
  have vanish : P.θ (1-A*v)=0 := by
    rw [eq, map_mul,eval_add_eta] at one
    rw [map_sub,map_one,map_mul,one,sub_self]
  obtain ⟨w,hw,ew⟩ := he.divide vanish
  let E := w-B*v
  let G := -(C*v)
  have hE : P.Fil (-t) E := (hw.weaken (by linarith)).sub ((hB.mul hv).weaken (by linarith))
  have hG : P.Fil (-u) G := (hC.mul hv).neg.weaken (by linarith)
  let L := G + E*E
  have hL : P.Fil (-u) L := hG.add ((hE.mul hE).weaken (by linarith))
  let z := v + P.η * (v*E + P.η*(v*L+P.η*0))
  refine ⟨z,⟨v,v*E,v*L,0,hv,(hv.mul hE).weaken (by linarith),
    (hv.mul hL).weaken (by linarith),rfl⟩,?_⟩
  have rel : y*v = 1 - P.η*E - P.η^2*G + P.η^3*D*v := by
    rw [eq]
    unfold E G
    linear_combination -ew
  have ez : z = v*(1+P.η*E+P.η^2*L) := by unfold z;ring
  refine ⟨E*L+G*E+P.η*G*L-D*v*(1+P.η*E+P.η^2*L),?_⟩
  rw [ez,← mul_assoc,rel]
  unfold L
  ring

end Slot
end ABC3.Period

