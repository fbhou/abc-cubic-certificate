import ABC3.TwelveVoucher
/-! Integral and reduced polynomial identities common to the ordinary
and ramified computations. -/
namespace ABC3.Twelve
namespace Packet
open Polynomial Finset Interpolation
variable {R : Type} [CommRing R] {j i : ℕ} {u : R}

theorem eval_eq (x : R) (l : List ℕ) : eval x l = Table.eval x 1 l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eval,Table.eval,ih,one_pow,mul_one]

theorem eval_map {S : Type} [CommRing S] (φ : R →+* S) (x : R) (l : List ℕ) :
    φ (eval x l)=eval (φ x) l := by
  rw [eval_eq,Table.eval_map,map_one,eval_eq]

theorem lead_map {S : Type} [CommRing S] (φ : R →+* S) (x : R) (j : ℕ) (l : List ℕ) :
    φ (lead j l x)=lead j l (φ x) := by rw [lead,map_mul,map_pow,eval_map,map_pow,lead]
theorem trail_map {S : Type} [CommRing S] (φ : R →+* S) (x : R) (l : List ℕ) :
    φ (trail l x)=trail l (φ x) := by rw [trail,eval_map,map_pow,trail]

noncomputable section

def error (j i : ℕ) : ℤ[X] :=
  lead j (Table.row j i) X - trail (Table.row j i) X

theorem normalize (h : Table.listed j i) (x : ℤ[X]) :
    C (ABC3.Twelve.factor j i:ℤ)*eval x (Table.row j i) = (forward 12 j i).comp x ∧
    C (ABC3.Twelve.factor j i:ℤ)*eval x (Table.row j i).reverse = (backward 12 j i).comp x := by
  have eq (k : ℕ) (hk : k ≤ i) :
      C (ABC3.Twelve.factor j i:ℤ)*(↑(Table.val (Table.row j i) k):ℤ[X])=C (rawA 12 j i k) := by
    rw [← factor_mul hk,map_mul,← Table.row_val h hk]
    simp
  constructor
  · rw [eval_eq,Table.expand,Table.row_length h,Finset.mul_sum,forward,Polynomial.sum_comp]
    apply sum_congr rfl
    intro k hk
    rw [one_pow,mul_one,← mul_assoc,eq k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_comp,
      C_comp,pow_comp,X_comp]
  · rw [eval_eq,Table.expand,List.length_reverse,Table.row_length h,Finset.mul_sum,
      backward,Polynomial.sum_comp]
    apply sum_congr rfl
    intro k hk
    have e : k<(Table.row j i).length := by rw [Table.row_length h];exact mem_range.mp hk
    have f : Table.val (Table.row j i).reverse k=Table.val (Table.row j i) (i-k) := by
      rw [Table.val,List.getElem?_reverse e,Table.row_length h,Nat.add_sub_cancel];rfl
    rw [f,one_pow,mul_one,← mul_assoc,eq (i-k) (by omega),mul_comp,C_comp,pow_comp,X_comp]

theorem normalized_error (h : Table.listed j i) :
    C (ABC3.Twelve.factor j i:ℤ) * error j i = residual 12 j i := by
  rw [error,mul_sub,lead,trail,mul_left_comm (C _) (X^j),
    (normalize h _).1,(normalize h _).2,Interpolation.residual]

theorem vanish_order (h : Table.listed j i) : (X-1)^(2*i+1) ∣ error j i := by
  apply transfer_pow (N:=1) (L:=C (ABC3.Twelve.factor j i:ℤ)) (by decide)
  · simp [factor_ne (Table.range h).1 (Table.range h).2 i]
  · rw [pow_one,comp_X,normalized_error h]
    exact residual_dvd (Table.range h).1 (Table.range h).2 _

theorem contact {k : ℕ} (h : Table.listed j i) : contactCoefficient 12 j i k =
    (ABC3.Twelve.factor j i:ℤ) * (taylor 1 (error j i)).coeff k := by
  rw [contactCoefficient,split_mark (Table.range h).1 (Table.range h).2,← normalized_error h,
    taylor_apply,mul_comp,C_comp,coeff_C_mul,taylor_apply]

theorem at_point (x : R) (j i : ℕ) : (error j i).eval₂ (Int.castRingHom R) x =
    lead j (Table.row j i) x-trail (Table.row j i) x := by
  let f := Polynomial.eval₂RingHom (Int.castRingHom R) x
  have g : f X=x := by simp [f]
  change f (error j i)=_
  rw [error,map_sub,lead_map,trail_map,g]

theorem projected {E : Type} [Field E] (x : E) (h : Table.listed j i) :
    lead j (Table.row j i) x=x^j*hom j i (x^12) 1 ∧
    trail (Table.row j i) x=hom j i 1 (x^12) := by
  simp only [lead,trail,eval_eq,Table.row_hom h,Table.row_reverse h,true_and]

end
end Packet
end ABC3.Twelve

namespace ABC3.Twelve.Packet
open Polynomial
noncomputable section
variable {R : Type} [CommRing R] {j i : ℕ} {a : Voucher}

theorem error_dvd (h : Table.listed j i) (x : R) :
    (x-1)^(2*i+1) ∣ lead j (Table.row j i) x-trail (Table.row j i) x := by
  let φ := eval₂RingHom (Int.castRingHom R) x
  have q := _root_.map_dvd φ (vanish_order h)
  rw [map_pow,map_sub,map_one,show φ X=x by simp [φ]] at q
  rw [← at_point]
  exact q

theorem mod_error (f : ℤ →+* R) (j i : ℕ) :
    (error j i).map f = lead j (Table.row j i) X-trail (Table.row j i) X := by
  let m := Polynomial.mapRingHom f
  change m (error j i) = _
  rw [error,map_sub,lead_map,trail_map,show m X=X by simp [m]]

theorem shifted_mod (f : ℤ →+* R) (j i : ℕ) :
    (taylor 1 (error j i)).map f =
      lead j (Table.row j i) (X+1)-trail (Table.row j i) (X+1) := by
  rw [map_taylor,map_one,mod_error,taylor_apply,map_one]
  let m : R[X] →+* R[X] := eval₂RingHom C (X+1)
  change m _ = _
  rw [map_sub,lead_map,trail_map,show m X=X+1 by simp [m]]

theorem boosted {p : ℕ} [Fact p.Prime] [CharP R p] (hp : a.p=p)
    (h : a.permitted j i) (b : valid p a.q j i a.y a.r a.swap (Table.row j i) (Table.row a.y a.r))
    (x : R) :
    (x-1)^(2*i+3) ∣ (head (reverseIf a.swap (Table.row a.y a.r)):R) *
      (lead j (Table.row j i) x-trail (Table.row j i) x) := by
  have hm := h.2.2.2.2.2.2.2.1
  have d := error_dvd h.2.2.2.2.2.1 (x^a.q)
  have e : x^a.q-1=(x-1)^a.q := by
    unfold Voucher.q
    rw [hp,sub_pow_char_pow,one_pow]
  rw [e,← pow_mul] at d
  have u := (pow_dvd_pow (x-1) hm).trans d
  obtain ⟨l,r⟩ := factor b x
  rw [mul_sub,l,r,← mul_sub]
  apply dvd_mul_of_dvd_right
  split
  · simpa only [neg_sub] using dvd_neg.mpr u
  · exact u

/-- Two additional zero coefficients after reduction modulo p. The
multiplicative constant is nonzero in the prime field. -/
theorem boost_coeff {p k : ℕ} (prime : p.Prime) (hp : a.p=p)
    (h : a.permitted j i) (b : valid p a.q j i a.y a.r a.swap (Table.row j i) (Table.row a.y a.r))
    (hk : k < 2*i+3) : (p:ℤ) ∣ (taylor 1 (error j i)).coeff k := by
  let : Fact p.Prime := ⟨prime⟩
  let φ := Int.castRingHom (ZMod p)
  let m := head (reverseIf a.swap (Table.row a.y a.r))
  have w := boosted hp h b (X+1 : (ZMod p)[X])
  rw [add_sub_cancel_right,← shifted_mod φ] at w
  have H := X_pow_dvd_iff.mp w k hk
  have e : ((m:(ZMod p)[X]))=C (m:ZMod p) := by simp
  rw [e,coeff_C_mul,coeff_map] at H
  have ne : (m:ZMod p) ≠ 0 := fun z => nonzero b
    (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff m p).mp z))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_eq_zero.mp H).resolve_left ne

end
end ABC3.Twelve.Packet

namespace ABC3.Twelve
open Polynomial Interpolation
noncomputable section

variable {E : Type} [Field E] {p j i : ℕ} {V : PrimeVal E p}
  {x : E} {t s b : ℚ}

theorem PrimeVal.int_at (V : PrimeVal E p) (a : ℤ) : V.At 0 (a:E) := by
  simpa only [PrimeVal.At,WithTop.coe_zero] using V.integer a

theorem PrimeVal.dvd_at (V : PrimeVal E p) {k : ℕ} {a : ℤ}
    (h : (↑(p^k):ℤ) ∣ a) : V.At k (a:E) := by
  obtain ⟨a,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow]
  have c := V.pow V.norm k
  rw [mul_one] at c
  exact (show V.At k ((p:E)^k) from c.ge).right (V.int_at a)

theorem PrimeVal.power_at (v : V.At t (x-1)) (P : ℤ[X])
    (h : ∀ k : ℕ, (taylor 1 P).coeff k ≠ 0 →
      ∃ a : ℚ, V.At a (((taylor 1 P).coeff k:E)) ∧ s ≤ a+k*t) :
    V.At s (P.eval₂ (Int.castRingHom E) x) := by
  have e : P.eval₂ (Int.castRingHom E) x =
      (taylor 1 P).eval₂ (Int.castRingHom E) (x-1) := by
    rw [eval₂_eq_eval_map,eval₂_eq_eval_map,map_taylor,map_one,taylor_eval,sub_add_cancel]
  rw [e,eval₂_eq_sum_range]
  refine V.sum_at _ _ ?_
  intro k _
  by_cases a : (taylor 1 P).coeff k=0
  · rw [a,map_zero,zero_mul];simp [PrimeVal.At]
  obtain ⟨r,m,g⟩ := h k a
  exact (m.mul (v.pow k)).weaken g

namespace Packet

theorem nonzero_index (h : Table.listed j i) {k : ℕ}
    (hne : (taylor 1 (error j i)).coeff k≠0) : 2*i+1 ≤ k := by
  have d := vanish_order h
  have g : X^(2*i+1) ∣ taylor 1 (error j i) := by
    obtain ⟨Q,hQ⟩ := d
    rw [taylor_apply,hQ,mul_comp,pow_comp,sub_comp,X_comp,one_comp,map_one,add_sub_cancel_right]
    exact dvd_mul_right _ _
  exact le_of_not_gt (fun hk => hne (X_pow_dvd_iff.mp g k hk))

theorem measure (h : Table.listed j i) (v : V.At t (x-1)) (ht : 0≤t) :
    V.At ((2*i+1:ℕ)*t) (lead j (Table.row j i) x - trail (Table.row j i) x) := by
  rw [← at_point]
  apply PrimeVal.power_at v
  intro k hk
  refine ⟨0,V.int_at _,?_⟩
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nonzero_index h hk) ht

theorem bonus_measure (h : Table.listed j i) (v : V.At t (x-1)) (ht : 1/2≤t)
    (a : Voucher) (hp : a.p=p)
    (ok : a.permitted j i)
    (packet : valid p a.q j i a.y a.r a.swap (Table.row j i) (Table.row a.y a.r)) :
    V.At ((2*i+1:ℕ)*t+1) (lead j (Table.row j i) x - trail (Table.row j i) x) := by
  rw [← at_point]
  apply PrimeVal.power_at v
  intro k hk
  have b := nonzero_index h hk
  by_cases high : k<2*i+3
  · have d := boost_coeff V.prime hp ok packet high
    have u := V.dvd_at (k:=1) (by simpa using d :
      (↑(p^1):ℤ) ∣ (taylor 1 (error j i)).coeff k)
    rw [Nat.cast_one] at u
    refine ⟨1,u,?_⟩
    rw [add_comm _ (1:ℚ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by linarith))
  · refine ⟨0,V.int_at _,?_⟩
    have u : ((2*i+1:ℕ):ℚ)+2 ≤ (k:ℚ) := by exact_mod_cast (by omega : 2*i+1+2≤k)
    nlinarith

def lowerCoef (p i k : ℕ) := i+i.factorial.factorization p-k.factorial.factorization p

theorem wild_measure (h : Table.listed j i) (v : V.At t (x-1)) (hp : p ∣ 12)
    (bound : ∀ k : ℕ, 2*i+1≤k → (2*i+1:ℕ)*t+b ≤ lowerCoef p i k + k*t) :
    V.At ((2*i+1:ℕ)*t+b) (lead j (Table.row j i) x - trail (Table.row j i) x) := by
  rw [← at_point]
  apply PrimeVal.power_at v
  intro k hk
  have h0 := Table.range h
  have hu : j.Coprime 12 := by
    have j0 := h.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at j0
    rcases j0 with rfl|rfl <;> decide
  have ne : ¬p ∣ j := fun d => V.prime.ne_one ((hu.coprime_dvd_left d).eq_one_of_dvd hp)
  have e := normalized_content h0.1 h0.2 V.prime hp ne (factor_dvd (Nat.zero_le i))
    (contact h) hk
  have m : 1 ≤ Nat.factorization 12 p := V.prime.factorization_pos_of_dvd (by decide) hp
  have g : lowerCoef p i k ≤ ((taylor 1 (error j i)).coeff k).natAbs.factorization p :=
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_mul_of_pos_right i m) _) _).trans e
  refine ⟨lowerCoef p i k,?_,bound k (nonzero_index h hk)⟩
  exact (show V.At _ _ from (V.int_order hk).ge).weaken (by exact_mod_cast g)

end Packet
end
end ABC3.Twelve

namespace ABC3.Twelve.PrimeVal
noncomputable section
open scoped Classical
variable {E : Type} [Field E] {p : ℕ} (V : PrimeVal E p)
  {x y z : E} {a b : ℚ}

def integers : Subring E where
  carrier := {x | V.At 0 x}
  one_mem' := V.unit_one.ge
  zero_mem' := by simp [At]
  mul_mem' := fun h g => At.right h g
  add_mem' := fun h g => At.add h g
  neg_mem' := fun h => At.neg h

def precision (d : ℚ) : Ideal V.integers where
  carrier := {x | V.At d x.val}
  zero_mem' := by change V.At d 0;simp [At]
  add_mem' := fun h g => At.add h g
  smul_mem' := fun c _ h => At.left h c.property

abbrev residue (d : ℚ) := V.integers ⧸ V.precision d

def red (d : ℚ) (x : E) : V.residue d :=
  if h : V.At 0 x then Ideal.Quotient.mk (V.precision d) ⟨x,h⟩ else 0

theorem red_eq {x y : E} {d : ℚ} (h : V.At 0 x) (g : V.At 0 y) :
    V.red d x=V.red d y ↔ V.At d (x-y) := by
  rw [red,red,dite_eq_left h,dite_eq_left g,Ideal.Quotient.eq]
  rfl

theorem red_zero (d : ℚ) : V.red d 0=0 := by
  rw [red,dite_eq_left (by simp [At] : V.At 0 0)]
  exact map_zero (Ideal.Quotient.mk (V.precision d))

theorem red_one (d : ℚ) : V.red d 1=1 := by
  rw [red,dite_eq_left V.at_one]
  exact map_one (Ideal.Quotient.mk (V.precision d))

theorem at_nat (n : ℕ) : V.At 0 (n:E) := by simpa [At] using V.nat n

theorem red_nat (d : ℚ) (n : ℕ) : V.red d (n:E)=n := by
  rw [red,dite_eq_left (V.at_nat n)]
  exact map_natCast (Ideal.Quotient.mk (V.precision d)) n

theorem red_zero_iff {d : ℚ} (h : V.At 0 x) : V.red d x=0 ↔ V.At d x := by
  rw [← V.red_zero d,V.red_eq h (V.at_zero (t:=0)),sub_zero]

theorem char {d : ℚ} (hd : 0<d) (h : d≤1) : CharP (V.residue d) p := by
  constructor
  intro n
  rw [← V.red_nat d n,V.red_zero_iff (V.at_nat n)]
  constructor
  · intro g
    by_contra a
    exact hd.not_ge (g.le (V.of_not_dvd a))
  · rintro ⟨r,rfl⟩
    rw [Nat.cast_mul]
    exact ((show V.At 1 (p:E) from V.norm.ge).right (V.at_nat r)).weaken h

theorem char_one : CharP (V.residue 1) p := V.char (by norm_num) le_rfl

variable {V}
theorem At.mul0 (h : V.At 0 x) (g : V.At 0 y) : V.At 0 (x*y) := h.right g
theorem At.pow0 (h : V.At 0 x) (k : ℕ) : V.At 0 (x^k) := by simpa using h.pow k

variable (V)
theorem red_add (d : ℚ) (h : V.At 0 x) (g : V.At 0 y) :
    V.red d (x+y)=V.red d x+V.red d y := by
  rw [red,dite_eq_left (h.add g),red,dite_eq_left h,red,dite_eq_left g,← map_add];rfl
theorem red_sub (d : ℚ) (h : V.At 0 x) (g : V.At 0 y) :
    V.red d (x-y)=V.red d x-V.red d y := by
  rw [red,dite_eq_left (h.sub g),red,dite_eq_left h,red,dite_eq_left g,← map_sub];rfl
theorem red_mul (d : ℚ) (h : V.At 0 x) (g : V.At 0 y) :
    V.red d (x*y)=V.red d x*V.red d y := by
  rw [red,dite_eq_left (h.mul0 g),red,dite_eq_left h,red,dite_eq_left g,← map_mul];rfl
theorem red_pow (d : ℚ) (h : V.At 0 x) (k : ℕ) :
    V.red d (x^k)=V.red d x^k := by
  rw [red,dite_eq_left (h.pow0 k),red,dite_eq_left h,← map_pow];rfl

theorem red_at {d : ℚ} (h : V.At 0 x) (g : V.At 0 y)
    (e : V.red d x=V.red d y) (u : V.At a y) (ha : a≤d) : V.At a x := by
  have c := (((V.red_eq h g).mp e).weaken ha).add u
  rwa [sub_add_cancel] at c

theorem red_packet (d : ℚ) (h : V.At 0 x) (l : List ℕ) :
    V.At 0 (Packet.eval x l) ∧
      V.red d (Packet.eval x l)=Packet.eval (V.red d x) l := by
  induction l with
  | nil => exact ⟨V.at_zero,V.red_zero _⟩
  | cons m r ih =>
    rw [Packet.eval,Packet.eval,V.red_add d (V.at_nat m) (h.mul0 ih.1),
      V.red_mul d h ih.1,ih.2,V.red_nat]
    exact ⟨(V.at_nat m).add (h.mul0 ih.1),rfl⟩

theorem lead (h : V.At 0 x) (j : ℕ) (l : List ℕ) :
    V.At 0 (Packet.lead j l x) := (h.pow0 j).mul0 (V.red_packet 1 (h.pow0 _) l).1

theorem trail (h : V.At 0 x) (l : List ℕ) : V.At 0 (Packet.trail l x) :=
  (V.red_packet 1 (h.pow0 _) l.reverse).1

theorem red_lead (d : ℚ) (h : V.At 0 x) (j : ℕ) (l : List ℕ) :
    V.red d (Packet.lead j l x)=Packet.lead j l (V.red d x) := by
  have e := V.red_packet d (h.pow0 12) l
  rw [Packet.lead,V.red_mul d (h.pow0 _) e.1,e.2,V.red_pow d h,V.red_pow d h];rfl

theorem red_trail (d : ℚ) (h : V.At 0 x) (l : List ℕ) :
    V.red d (Packet.trail l x)=Packet.trail l (V.red d x) := by
  rw [Packet.trail,(V.red_packet d (h.pow0 _) _).2,V.red_pow d h];rfl
end
end ABC3.Twelve.PrimeVal

namespace ABC3.Twelve

def turn {E : Type} (b : Bool) (w : E × E) := if b then w.swap else w
def pair {E : Type} [CommRing E] (j i : ℕ) (x : E) :=
  (Packet.lead j (Table.row j i) x,Packet.trail (Table.row j i) x)
def splitRow {E : Type} [CommRing E] (flag rev : Bool) (j i : ℕ) (x : E) :=
  let a := turn rev (pair j i x)
  if flag then (a.2,a.1-a.2) else a

theorem turn_twice {E : Type} (b c : Bool) (w : E × E) :
    turn b (turn c w)=turn (b ^^ c) w := by cases b <;> cases c <;> rfl

namespace Split
variable {R S : Type} [CommRing R] [CommRing S] {p q j i y r : ℕ} {d : Bool}
def arrow (f : R →+* S) (w : R × R) := (f w.1,f w.2)
theorem turn_map (b : Bool) (f : R →+* S) (w : R × R) :
    arrow f (turn b w)=turn b (arrow f w) := by cases b <;> rfl

theorem row_map (f : R →+* S) (flag rev : Bool) (j i : ℕ) (x : R) :
    arrow f (splitRow flag rev j i x)=splitRow flag rev j i (f x) := by
  cases flag <;> cases rev <;>
    simp [splitRow,pair,arrow,turn,Packet.lead_map,Packet.trail_map]

theorem transfer [CharP R p] (h : Packet.valid p q j i y r d (Table.row j i) (Table.row y r))
    (flag rev : Bool) (x : R) :
    let k : R := Packet.head (Packet.reverseIf d (Table.row y r))
    let c := Packet.cofactor q j i y r d (Table.row j i) x
    let a := splitRow flag rev j i x
    let b := splitRow flag (rev ^^ d) y r (x^q)
    k*a.1=c*b.1 ∧ k*a.2=c*b.2 := by
  obtain ⟨e,f⟩ := Packet.factor h x
  cases d <;> cases rev <;> cases flag <;>
    simp only [splitRow,pair,turn,Bool.false_eq_true,ite_false,ite_true,Bool.false_xor,
      Bool.true_xor,Bool.not_true,Bool.not_false,Prod.fst_swap,Prod.snd_swap,mul_sub] at e f ⊢ <;>
    rw [e,f] <;> exact ⟨rfl,rfl⟩

end Split
end ABC3.Twelve

namespace ABC3.Twelve.PrimeVal
noncomputable section

variable {E : Type} [Field E] {p q j i y r : ℕ} {x : E} {V : PrimeVal E p}
  {A B : E × E} {d t : ℚ}

def regular (V : PrimeVal E p) (W : E × E) := V.At 0 W.1 ∧ V.At 0 W.2
def multiple (V : PrimeVal E p) (d : ℚ) (q : ℕ) (A B : E × E) : Prop :=
  ∃ k : V.residue d, V.red d A.1=k*V.red d B.1^q ∧ V.red d A.2=k*V.red d B.2^q

theorem regular_pair (hx : V.At 0 x) (flag rev : Bool) (j i : ℕ) :
    V.regular (splitRow flag rev j i x) := by
  have a := V.lead hx j (Table.row j i)
  have b := V.trail hx (Table.row j i)
  cases flag <;> cases rev
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩
  · exact ⟨b,a.sub b⟩
  · exact ⟨a,b.sub a⟩

theorem red_split (hx : V.At 0 x) (d : ℚ) (flag rev : Bool) (j i : ℕ) :
    (V.red d (splitRow flag rev j i x).1,V.red d (splitRow flag rev j i x).2) =
      splitRow flag rev j i (V.red d x) := by
  have a := V.lead hx j (Table.row j i)
  have b := V.trail hx (Table.row j i)
  cases flag <;> cases rev <;> simp only [splitRow,pair,turn,Bool.false_eq_true,ite_false,
    ite_true,Prod.fst_swap,Prod.snd_swap,V.red_sub d a b,V.red_sub d b a,
    V.red_lead d hx,V.red_trail d hx]; rfl

theorem unit_red {k : ℕ} (h : k%p≠0) (V : PrimeVal E p) (d : ℚ) :
    ∃ m : V.residue d, m*(k:V.residue d)=1 := by
  have u := V.of_not_dvd (n:=k) (fun e => h (Nat.mod_eq_zero_of_dvd e))
  have g := V.inv u
  rw [neg_zero] at g
  refine ⟨V.red d (k:E)⁻¹,?_⟩
  rw [← V.red_nat,← V.red_mul d g.ge u.ge,inv_mul_cancel₀ (V.nz u),V.red_one]

theorem packet_multiple {a : Voucher} (hx : V.At 0 x) (hp : a.p=p)
    (h : Packet.valid p a.q j i a.y a.r a.swap (Table.row j i) (Table.row a.y a.r))
    (flag rev : Bool) :
    V.multiple 1 a.q (splitRow flag rev j i x) (splitRow flag (rev ^^ a.swap) a.y a.r x) := by
  let : Fact p.Prime := ⟨V.prime⟩
  let : CharP (V.residue 1) p := V.char_one
  let f := iterateFrobenius (V.residue 1) p a.lag
  let b := Packet.cofactor a.q j i a.y a.r a.swap (Table.row j i) (V.red 1 x)
  let X := splitRow flag rev j i x
  let Y := splitRow flag (rev ^^ a.swap) a.y a.r x
  have e : splitRow flag rev j i (V.red 1 x)=(V.red 1 X.1,V.red 1 X.2) :=
    (red_split hx 1 flag rev j i).symm
  have l : splitRow flag (rev ^^ a.swap) a.y a.r ((V.red 1 x)^a.q) =
      (V.red 1 Y.1^a.q,V.red 1 Y.2^a.q) := by
    have m := Split.row_map f flag (rev ^^ a.swap) a.y a.r (V.red 1 x)
    rw [← red_split hx] at m
    have fq : ∀ z, f z = z^a.q := by intro z;rw [Voucher.q,hp];exact iterateFrobenius_def _ _ _
    rw [fq] at m
    exact m.symm.trans (Prod.ext (fq _) (fq _))
  have g := Split.transfer h flag rev (V.red 1 x)
  dsimp only at g
  rw [e,l] at g
  obtain ⟨m,hm⟩ := unit_red (Packet.nonzero h) V 1
  refine ⟨m*b,?_,?_⟩
  · change V.red 1 X.1=m*b*V.red 1 Y.1^a.q
    rw [mul_assoc,← g.1,← mul_assoc,hm,one_mul]
  · change V.red 1 X.2=m*b*V.red 1 Y.2^a.q
    rw [mul_assoc,← g.2,← mul_assoc,hm,one_mul]

end
end ABC3.Twelve.PrimeVal

namespace ABC3.Twelve.PrimeVal
noncomputable section
variable {E : Type} [Field E] {p s : ℕ} {x y X Y u : E} {V : PrimeVal E p}
  {A B : E × E} {d w t : ℚ}

theorem multiple.zero (m : V.multiple d (p^s) A B)
    (hd : 0<d) (hd' : d≤1) (ha : V.regular A) (hb : V.regular B)
    (hx : V.At 0 x) (hy : V.At 0 y) (hX : V.At 0 X) (hY : V.At 0 Y)
    (gx : V.At d (X-x^(p^s))) (gy : V.At d (Y-y^(p^s)))
    (z : B.1*x+B.2*y=0) : V.At d (A.1*X+A.2*Y) := by
  let : Fact p.Prime := ⟨V.prime⟩
  let : CharP (V.residue d) p := V.char hd hd'
  obtain ⟨k,g,h⟩ := m
  have f := (V.red_eq hX (hx.pow0 _)).mpr gx
  have l := (V.red_eq hY (hy.pow0 _)).mpr gy
  have b := congrArg (V.red d) z
  rw [V.red_add d (hb.1.mul0 hx) (hb.2.mul0 hy),V.red_mul d hb.1 hx,
      V.red_mul d hb.2 hy,V.red_zero] at b
  have f0 : (V.red d B.1*V.red d x+V.red d B.2*V.red d y)^(p^s)=0 := by
    rw [b,zero_pow (pow_pos V.pos s).ne']
  rw [add_pow_char_pow,mul_pow,mul_pow] at f0
  rw [← V.red_zero_iff ((ha.1.mul0 hX).add (ha.2.mul0 hY)),
    V.red_add d (ha.1.mul0 hX) (ha.2.mul0 hY), V.red_mul d ha.1 hX,
    V.red_mul d ha.2 hY,f,l,g,h,V.red_pow d hx,V.red_pow d hy,
    mul_assoc,mul_assoc,← mul_add,f0,mul_zero]

theorem multiply_at {a b : E} {k : V.residue d} (ha : V.At 0 a) (hb : V.At 0 b)
    (f : V.red d a=k*V.red d b) (ht : V.At t b) :
    V.At (min d t) a := by
  obtain ⟨z,ez⟩ := Ideal.Quotient.mk_surjective k
  have r : V.At 0 z.val := z.property
  have u : V.red d z.val=k := by rw [red,dite_eq_left r];exact ez
  exact V.red_at ha (r.mul0 hb) (by rw [V.red_mul d r hb,u,f])
    ((ht.left r).weaken (min_le_right _ _)) (min_le_left _ _)

theorem multiple.raise (m : V.multiple d (p^s) A B)
    (ha : V.regular A) (hb : V.regular B)
    (hx : V.At 0 x) (hX : V.At 0 X)
    (gx : V.At d (X-x^(p^s))) (low : V.At t (B.1*x)) :
    V.At (min d ((p^s:ℕ)*t)) (A.1*X) := by
  obtain ⟨k,g,_⟩ := m
  apply multiply_at (k:=k) (ha.1.mul0 hX) ((hb.1.mul0 hx).pow0 _) _ (low.pow _)
  rw [V.red_mul d ha.1 hX, (V.red_eq hX (hx.pow0 _)).mpr gx,
    V.red_pow d hx,V.red_pow d (hb.1.mul0 hx),V.red_mul d hb.1 hx,g,mul_pow,mul_assoc]

theorem At.cancel (h : V.At t (x*y)) (ex : V.ν x=w) : V.At (t-w) y := by
  simpa only [mul_div_cancel_left₀ _ (V.nz ex)] using divide_at h ex

theorem gate_left (h : V.ν u=w) (e : A.1*u*x+A.2*y=0)
    (g : V.At t A.2) (hy : V.At 0 y) : V.At (t-w) (A.1*x) := by
  apply At.cancel _ h
  rw [show u*(A.1*x)=-(A.2*y) by linear_combination e]
  exact (g.right hy).neg

theorem gate_right (h : V.ν u=w) (e : A.1*u*x+A.2*y=0)
    (f : V.At t A.1) (hx : V.At 0 x) : V.At (t+w) (A.2*y) := by
  rw [show A.2*y=-(A.1*u*x) by linear_combination e]
  exact ((f.mul h.ge).right hx).neg

theorem unit_zero (e : A.1*x+A.2*y=0) (g : V.ν A.2=t)
    (f : V.At w (A.1*x)) : V.At (w-t) y := by
  apply At.cancel _ g
  rw [show A.2*y=-(A.1*x) by linear_combination e]
  exact f.neg

end
end ABC3.Twelve.PrimeVal

