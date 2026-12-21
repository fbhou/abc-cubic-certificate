import ABC3.TwelveChoose
namespace ABC3.Twelve
open Period Period.Slot PrimeVal
variable {E : Type} [Field E] {V : PrimeVal E 2} {F : Subfield E}
  {x y z w : E} {s t a b c d v : ℚ} {m n : ℕ}


theorem peel_square (f : CoeffBound V F (x^2-1) s a d)
    (v : V.ν (x-1)=t) (ht : 0<t)
    (aa : 0≤a) (dd : 1≤d) (h₁ : s≤2*t) (h₂ : s≤1+t)
    (r : 1+(t-b)≤s-a) (e : 1+(t-c)≤s-d)
    (w : b≤c) (u : 1+(t-c)≤2*(t-b)) :
    CoeffBound V F (x-1) t b c := by
  intro R K _ _ P L B
  have hd := B.precise_two
  rw [Lift.D,map_ofNat] at hd
  have he := (L.natural 2).trans (show V.ν ((2:ℕ):E)=((1:ℚ):WithTop ℚ) by simpa using V.norm)
  have hv := (L.val _).trans (close_value v ht)
  have val := L.at_iff.mpr (show V.At t (x-1) from v.ge)
  rw [map_sub,map_one] at val
  rw [Lift.D,map_sub,map_one]
  have mk : P.At 0 (↑(Nat.choose 2 2):R) := integral_at (natCast_mem P.S _)
  refine open_near L.full he mk (d:=1-0) (by rw [Nat.cast_ofNat];exact Jet.pair hd) hv val ht.le
    ?_ ?_ (by linarith) (by linarith) (by linarith)
  · have g := (f L B).jet
    rw [map_sub,map_pow,map_one] at g
    exact g.weaken (by linarith) r e
  · intro y y₀
    rw [show (1+y)^2-1=2*y+y^2 by ring]
    have h := Jet.right hd y₀
    exact (h.weaken (by linarith) (by linarith) (by linarith)).add
      (((y₀.pow 2).weaken (by push_cast;linarith)).jet _ _)

theorem cyclic_two (hz : IsPrimitiveRoot z 12) (hm : 0<m)
    (v : V.ν (x^12-1)=((m:ℚ):WithTop ℚ)) (mem : x^12∈F) :
    ∃ w : E, w^12=1 ∧ (Region.cyclic 2 m).holds V F x w := by
  obtain ⟨w,h,u,t,u₀,t₀,v₁,v₂,a,b⟩ := choose4 hz (by positivity) v
  have val := close_power (n:=3) v₂ t₀ (by decide)
  have f : CoeffBound V F (((x/w)^6)^2-1) m 0 1 := by
    rw [← pow_mul,show 6*2=12 by decide,scaled_power x h]
    exact fun _ B => B.precise (F.sub_mem mem F.one_mem) v
  rw [branch_min V.prime] at a b
  norm_num at a b
  refine ⟨w,h,?_⟩
  rw [Region.cyclic,ite_eq_right (by decide : ¬(2:ℕ)≥5),ite_eq_left rfl]
  split
  next e =>
    subst m
    have eq : u=1/2 ∧ t=1/4 := by norm_num at a;constructor <;> grind
    obtain ⟨rfl,rfl⟩ := eq
    have g : CoeffBound V F ((x/w)^6-1) (1/2) (1/2) (3/2) := peel_square (b:=1/2) (c:=3/2) f v₁ u₀ (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show ((x/w)^6)=((x/w)^3)^2 by ring] at g
    have l : CoeffBound V F ((x/w)^3-1) (1/4) (5/4) (13/4) := peel_square (b:=5/4) (c:=13/4) g val t₀ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by simpa using v,v₂,?_⟩
    have r : CoeffBound V F (x/w-1) (1/4) (5/4) (13/4) := close_bound (by decide : ¬2∣3) v₂ t₀ (by norm_num) (by norm_num) l
    intro R K _ _ P L B
    have h' := (r L B).weaken (by norm_num : (0:ℚ)≤1/4) (a:=1) (d:=3) (by norm_num) (by norm_num)
    simpa using h'.add (L.one.decay (by norm_num) (by norm_num))
  next e =>
    have hl : (2:ℚ)≤m := by exact_mod_cast (by omega : 2≤m)
    have e₁ : u=m-1 := by grind
    have g : CoeffBound V F ((x/w)^6-1) u 0 1 := peel_square (b:=0) (c:=1) f v₁ u₀ le_rfl le_rfl
      (by grind) (by grind) (by linarith) (by linarith) (by norm_num) (by linarith)
    rw [show ((x/w)^6)=((x/w)^3)^2 by ring] at g
    split
    next e₂ =>
      subst m
      have et : t=1/2 := by norm_num at e₁;grind
      subst t
      refine ⟨by simpa using v,v₂,close_bound (n:=3) (by decide) v₂ t₀ (by norm_num)
        (by norm_num) ?_,by simp⟩
      norm_num at e₁
      exact peel_square g val t₀ le_rfl le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by norm_num) (by norm_num)
    next e₂ =>
      have ge : (3:ℚ)≤m := by exact_mod_cast (by omega : 3≤m)
      have et : t=m-2 := by grind
      subst t
      refine ⟨v,v₂,close_bound (n:=3) (by decide) v₂ t₀ (by norm_num) (by norm_num) ?_,by simp⟩
      exact peel_square g val t₀ le_rfl le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by norm_num) (by linarith)

end ABC3.Twelve
