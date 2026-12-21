import ABC3.Decay
import ABC3.Weighted

namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {x a : R} {t s e d v b c u w : ℚ} {n : ℕ}

theorem Fil.near (h : P.Fil t a) (ht : 0 ≤ t) (n : ℕ) :
    P.Fil t ((1+a)^n-1) := by
  induction n with
  | zero => rw [pow_zero,sub_self];exact P.fil_vanish _
  | succ k ih =>
    rw [show (1+a)^(k+1)-1 = ((1+a)^k-1)*(1+a)+a by ring]
    exact (ih.right (P.S.add_mem P.S.one_mem (h.mem ht))).add h

theorem open_near (full : P.Full)
    (he : P.ord (n:R) = e) (hm : P.At v (n.choose 2:R)) (hd : P.Pair n e d)
    (val : P.ord x = 0) (hx : P.At t (x-1)) (ht : 0 ≤ t)
    (jet : P.Jet (x^n-1) (e+b) (e+b) (e+c))
    (trial : ∀ a : R, P.Fil t a → P.Jet ((1+a)^n-1) (e+b) (e+b) (e+c))
    (hcb : c ≤ b) (h1 : e+c ≤ d+b) (h2 : e+c ≤ 2*b+v) :
    P.Jet (x-1) t b c := by
  obtain ⟨a,ha,eq⟩ := hx.lift
  have hv : P.θ (1+a) = P.θ x := by rw [map_add,eq,map_sub];ring
  have ev : P.ord (1+a)=((0:ℚ):WithTop ℚ) := by unfold ord;rw [hv];simpa [ord] using val
  have mem := P.S.add_mem P.S.one_mem (ha.mem ht)
  have dh := hd.right (P.fil_zero.mpr (P.S.pow_mem mem (n-1)))
  rw [add_zero,add_zero] at dh
  have dv : P.ord ((n:R)*(1+a)^(n-1))=e := by rw [ord_mul,he,ord_pow ev];simp
  obtain ⟨u,h⟩ := expansion x (1+a) n
  have m := (hm.mul (integral_at (P.S.pow_mem mem (n-2)))).strip
      (y:=(x-(1+a))*u) (by rw [map_mul,map_sub,hv,sub_self,zero_mul])
  rw [add_zero] at m
  refine implicit_jet full ha eq.symm dh dv m ?_ hcb h1 h2
  rw [show x-1-a=x-(1+a) by ring,← h,show x^n-(1+a)^n=x^n-1-((1+a)^n-1) by ring]
  exact jet.sub (trial a ha)

theorem Decay.near_root (full : P.Full) (he : P.ord (n:R) = 0)
    (val : P.ord x = 0) (hx : P.At t (x-1)) (ht : 0 ≤ t)
    (jet : P.Decay (x^n-1) t b c) (hb : 0 ≤ b) (hc : 2*b ≤ c) :
    P.Decay (x-1) t b c := by
  refine open_near full (e:=0) (by simpa using he)
    (integral_at (natCast_mem P.S _)) (Jet.nat P _).pair val hx ht ?_ ?_ (by linarith)
    (by linarith) (by linarith)
  · exact Jet.weaken jet (by linarith) (by linarith) (by linarith)
  · intro a ha
    exact ((ha.near ht n).weaken (by linarith)).jet _ _

/-- For the three ramified primes the binomial expansion has just two
kinds of terms, the multiple of p a and the last a^p. -/
theorem tiny_binomial (h : a ∈ P.S) (hn : n=2 ∨ n=3 ∨ n=5) :
    ∃ z ∈ P.S, (1+a)^n-1=(n:R)*a*z + a^n := by
  have u := P.S.one_mem
  rcases hn with rfl|rfl|rfl
  · exact ⟨1,u,by ring⟩
  · exact ⟨1+a,P.S.add_mem u h,by ring⟩
  · refine ⟨1+(a+a)+(a^2+a^2)+a^3,
      P.S.add_mem (P.S.add_mem (P.S.add_mem u (P.S.add_mem h h))
        (P.S.add_mem (P.S.pow_mem h _) (P.S.pow_mem h _))) (P.S.pow_mem h _),?_⟩
    ring

theorem trial_prime (hn : n=2 ∨ n=3 ∨ n=5) (pjet : P.Decay (n:R) 1 d (2*d))
    (ht : 0 ≤ t) (ha : P.Fil t a) (h1 : s ≤ 1+t) (h2 : s ≤ n*t) :
    P.Decay ((1+a)^n-1) s d (2*d) := by
  obtain ⟨z,hz,h⟩ := tiny_binomial (ha.mem ht) hn
  rw [h]
  have g := ((Jet.right pjet ha).right (P.fil_zero.mpr hz))
  exact (g.weaken (by linarith) (by linarith) (by linarith)).add (((ha.pow n).weaken h2).jet _ _)

theorem wild_near (full : P.Full) (hn : n=2 ∨ n=3 ∨ n=5)
    (he : P.ord (n:R) = ((1:ℚ):WithTop ℚ)) (h₂ : P.ord 2 = v)
    (hd : P.Decay (n:R) 1 d (2*d)) (val : P.ord x = 0) (hx : P.At t (x-1)) (ht : 0 ≤ t)
    (jet : P.Decay (x^n-1) s d (2*d)) (h1 : s ≤ 1+t) (h2 : s ≤ n*t)
    (hd0 : 0 ≤ d) (h3 : 1+b ≤ s-d) (h4 : 1+c ≤ s-2*d)
    (h5 : c ≤ b-d) (h6 : c ≤ 2*b-v) :
    P.Jet (x-1) t b c := by
  refine open_near full he (at_choose he h₂) (Jet.pair hd) val hx ht ?_ ?_
    (by linarith) (by linarith) (by linarith)
  · exact Jet.weaken jet (by linarith) (by linarith) (by linarith)
  · intro a ha
    exact Jet.weaken (trial_prime hn hd ht ha h1 h2) (by linarith) (by linarith) (by linarith)

end ABC3.Period.Slot

namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
variable {x a : R} {t s e d v b c u w : ℚ} {n : ℕ}

theorem solve_power (full : P.Full) (hn : 2 ≤ n)
    (he : P.ord (n:R) = e) (h₂ : P.At (e-v) (n.choose 2:R)) (hd : P.Pair n e d)
    (ha : P.Fil s a) (hx : P.θ x = P.θ a) (val : P.ord a = s)
    (jet : P.Jet (x^n-a^n) (e+(n-1:ℕ)*s+b) (e+(n-1:ℕ)*s+b) (e+(n-1:ℕ)*s+c))
    (hcb : c ≤ b) (h1 : e+c ≤ d+b) (h2 : c+s+v ≤ 2*b) :
    P.Jet x s b c := by
  obtain ⟨u,h⟩ := expansion x a n
  rw [h] at jet
  have m := (h₂.mul ((ha.pow (n-2)).atLeast)).strip
      (y:=(x-a)*u) (by rw [map_mul,map_sub,hx,sub_self,zero_mul])
  have dv : P.ord ((n:R)*a^(n-1)) = ((e + (n-1:ℕ)*s:ℚ):WithTop ℚ) := by
    rw [P.ord_mul,he,ord_pow val,WithTop.coe_add]
  refine implicit_jet full ha hx (hd.right (ha.pow (n-1))) dv m jet hcb (by linarith) ?_
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub hn]
  push_cast;linarith

theorem solve_root (full : P.Full) (hn : 2 ≤ n)
    (he : P.ord (n:R) = e) (h₂ : P.At (e-v) (n.choose 2:R)) (hd : P.Pair n e d)
    (val : P.ord x = s)
    (jet : P.Jet (x^n) (n*s) (n*s+u) (n*s+w))
    (h0 : e+b ≤ s) (h1 : e+b ≤ s+u) (h2 : e+c ≤ s+w)
    (h3 : c ≤ b) (h4 : e+c ≤ d+b) (h5 : c+s+v ≤ 2*b) :
    P.Jet x s b c := by
  obtain ⟨a,ha,eq⟩ := (show P.At s x from val.ge).lift
  have ev : P.ord a = s := by unfold ord; rw [eq];exact val
  apply solve_power full hn he h₂ hd ha eq.symm ev _ h3 h4 h5
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  exact (jet.weaken (by linarith) (by linarith) (by linarith)).sub
    (((ha.pow n).weaken (by linarith)).jet _ _)

end ABC3.Period.Slot

namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K}
  {u f g X Y : R} {δ r : ℚ} {k n : ℕ}
  {pre : R → R → Prop} {s : ℕ → ℚ}

/-- Remove a common scalar even if its evaluation is not a unit in O.
The preceding kernels and both integral inputs are unchanged. -/
theorem Entry.unscale (h : P.Entry (u*f) (u*g) X Y k r) (full : P.Full)
    (val : P.ord u=δ) : P.Entry f g X Y k (r-δ) := by
  obtain ⟨hx,hy,z,e,w⟩ := h
  rw [mul_assoc,mul_assoc,← mul_add] at e
  obtain ⟨v,eq⟩ := full.cancel (theta_ne val)
    (show P.η^k ∣ u*(f*X+g*Y) from ⟨_,e⟩)
  refine ⟨hx,hy,v,eq,?_⟩
  rw [eq,mul_left_comm] at e
  have h : u*v=z := P.eta_regular k e
  rw [← h,P.ord_mul,val] at w
  apply le_antisymm <;> apply (WithTop.add_le_add_iff_left (WithTop.coe_lt_top δ).ne).mp
  all_goals rw [w,← WithTop.coe_add,add_sub_cancel]

theorem Reads.unscale (h : P.Reads pre (u*f) (u*g) n s)
    (full : P.Full) (val : P.ord u=δ) : P.Reads pre f g n (fun k => s k - δ) := by
  intro k hk
  obtain ⟨x,y,hp,e⟩ := h k hk
  exact ⟨x,y,hp,e.unscale full val⟩

theorem amount_split (h : Normal n) (s : ℕ → ℚ) (δ : ℚ) :
    amount n s=n*δ+amount n (fun k => s k-δ) := by
  rcases cases_order h with a|a|a <;> rw [a] <;> norm_num [amount] <;> ring

theorem Reads.mono {post : R → R → Prop} (h : P.Reads pre f g n s)
    (u : ∀ X Y, X ∈ P.S → Y ∈ P.S → pre X Y → post X Y) :
    P.Reads post f g n s := by
  intro k hk
  obtain ⟨x,y,hp,e⟩ := h k hk
  exact ⟨x,y,u x y e.1 e.2.1 hp,e⟩

theorem bracket_undo (P : Slot R K) (a : ℚ) (X : R) :
    P.T (-(a/2))*(P.T a*X)=P.T (a/2)*X := by
  rw [← mul_assoc,← P.Tadd,show -(a/2)+a=a/2 by ring]

end ABC3.Period.Slot

namespace ABC3.Period.Slot
variable {R K : Type} [CommRing R] [Field K] {P : Slot R K} {x y : R} {s b c : ℚ}

theorem jet_reciprocal (h : P.Full) (u : P.ord x=s) :
    ∃ a, P.η^3 ∣ 1-x*a := by
  have ne := theta_ne u
  have v : 0 ≤ P.v (P.θ (P.T s)/P.θ x) := by
    apply (WithTop.add_le_add_iff_left (WithTop.coe_lt_top s).ne).mp
    rw [add_zero]
    change P.v (P.θ x)=_ at u
    have eq := P.v.map_mul (P.θ x) (P.θ (P.T s)/P.θ x)
    rw [mul_div_cancel₀ _ ne,P.shift,u] at eq
    exact eq.le
  obtain ⟨a,_,e⟩ := P.onto _ v
  let w := P.T (-s)*a
  have f : P.θ (1-x*w)=0 := by
    unfold w
    rw [map_sub,map_one,map_mul,map_mul,e,mul_left_comm,mul_div_cancel₀ _ ne,
      ← map_mul,← P.Tadd,neg_add_cancel,P.Tzero,map_one,sub_self]
  obtain ⟨z,hz⟩ := h.dvd f
  refine ⟨w*(1+P.η*z+(P.η*z)^2),z^3,?_⟩
  linear_combination (1+P.η*z+(P.η*z)^2)*hz

theorem decay_quotient (h : P.Full) (u : P.ord x=s) (a : P.Decay x s b c)
    (v : P.Decay y s b c) (hb : 0≤b) (hc : 2*b≤c) :
    ∃ r, P.η^3∣y-x*r ∧ P.Jet r 0 (-b) (-c) := by
  obtain ⟨w,g⟩ := jet_reciprocal h u
  have e : P.η^3 ∣ y-x*(w*y) := by
    rw [show y-x*(w*y)=(1-x*w)*y by ring]
    exact dvd_mul_of_dvd_left g _
  have f : P.Decay (x*(w*y)) s b c := Jet.congr v
    (by rw [← neg_sub y, dvd_neg];exact e)
  refine ⟨_,e,?_⟩
  simpa [Decay] using Decay.divide h a f u rfl hb hc

theorem gen_decay (h : P.Full) (u : P.ord x=s) (hx : x∈P.S) (hs : 0≤s)
    (hb : s≤b) (hc : 2*b≤c) : P.Decay x s b c :=
  (Jet.split h ((P.fil_zero.mpr hx).jet _ _) u.ge hs).weaken le_rfl (by linarith) (by linarith)

end ABC3.Period.Slot
