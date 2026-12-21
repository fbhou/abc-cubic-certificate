import ABC3.TwelvePolynomial
import ABC3.TwelveReward
namespace ABC3.Twelve.FiniteCost
open PrimeVal
variable {p j i k : ℕ} {E : Type} [Field E] {V : PrimeVal E p}
    {x : E} {s t : ℚ}

theorem shift_pos (p : ℕ) (di : Bool) : 30 ≤ slope p di := by unfold slope;split_ifs <;> decide

theorem extra_charge (hp : special p) (di : Bool) (prime : p.Prime) (hi : i ≤ 5)
    (ht : (slope p di:ℚ)/60 ≤ t) (k : ℕ) (hk : 2*i+1≤k) :
    ((2*i+1:ℕ):ℚ)*t+(((factors p).get i di).extra:ℚ)/60 ≤
      Packet.strongerCoef p i k + k*t := by
  have w : transverseTest p di i (factors p).valuation ((factors p).get i di) := by
    have r := (Bool.and_eq_true_iff.mp (spec_p hp).2).2
    have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r i
      (List.mem_range.mpr (show i < 6 by omega)))
    rw [(spec_p hp).1] at a
    cases di
    · exact a.1
    · exact a.2
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp w
  have cap := (of_decide_eq_true h).2
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have lin : ((factors p).get i di).extra ≤
      60*Packet.strongerCoef p i (2*i+1+l)+l*slope p di := by
    by_cases a : l<4*i+1
    · have u := of_decide_eq_true (List.all_eq_true.mp g l (List.mem_range.mpr a))
      rw [fact_value hp prime (by omega : i < 42),
        fact_value hp prime (by omega : 2*i+1+l<42)] at u
      exact u
    · have b := Nat.mul_le_mul_left l (shift_pos p di)
      omega
  have f := Nat.cast_le (α:=ℚ) |>.mpr lin
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at f
  rw [Nat.cast_add (2*i+1)]
  linarith only [f,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg l)]

theorem transverse (hp : special p) (di : Bool) (hj : Table.listed j i)
    (ht : (slope p di:ℚ)/60≤t) (v : V.At t (x-1)) (rev : Bool) :
    V.At (((2*i+1:ℕ):ℚ)*t+(((factors p).get i di).extra:ℚ)/60)
      (splitRow true rev j i x).2 := by
  have h : p∣12 := by rcases hp with rfl|rfl <;> decide
  have l : i ≤ 5 := by
    have e := hj.2
    have z := hj.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl <;> simp [Profile.depth] at e <;> omega
  have u := Packet.stronger_measure hj v h (extra_charge hp di V.prime l ht)
  cases rev
  · exact u
  have f := u.neg
  rw [neg_sub] at f;exact f

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open PrimeVal
variable {p j i k : ℕ} {E : Type} [Field E] {V : PrimeVal E p}
    {x : E} {s t : ℚ} {r : List ℕ}

theorem length_of (hp : special p) (h : Table.listed j i) :
    (table j i).length=i+1 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (expansion_verified h hp true).1).1).trans
    (Table.row_length h)

theorem poly_sum (r : List ℕ) (x : E) :
    Packet.eval x r = ∑ k ∈ Finset.range r.length, (Table.val r k:E)*x^k := by
  rw [Packet.eval_eq,Table.expand]
  simp only [one_pow,mul_one]

theorem boundEval (r : List ℕ) (hx : V.At s x)
    (f : ∀ k, k<r.length → V.At (t-k*s) (Table.val r k:E)) :
    V.At t (Packet.eval x r) := by
  rw [poly_sum]
  apply V.sum_at
  intro k hk
  have w := (f k (Finset.mem_range.mp hk)).mul (hx.pow k)
  rwa [sub_add_cancel] at w

theorem enough (V : PrimeVal E p) {a n : ℕ} (h : ordEnough p n a) :
    V.At (a/60) (n:E) := by
  have e : p^((a+59)/60)∣n := Nat.dvd_of_mod_eq_zero (by simpa [ordEnough] using h)
  have u := V.dvd_at (a:=(n:ℤ)) (k:=(a+59)/60) (by exact_mod_cast e)
  rw [Int.cast_natCast] at u
  apply u.weaken
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<60)]
  exact_mod_cast (by omega : a≤(a+59)/60*60)

theorem vertical (hp : special p) (di : Bool) (h : Table.listed j i)
    (v : V.At ((reach p di:ℚ)/60) (x-1)) :
    V.At ((((factors p).get i di).first:ℚ)/60) (Packet.eval x (Table.row j i)) := by
  rw [eval_at x h]
  apply boundEval _ v
  intro k hk
  rw [length_of hp h] at hk
  have f := (expansion_verified h hp di).2.2
  have e := List.all_eq_true.mp f k (List.mem_range.mpr hk)
  apply (enough V e).weaken
  have m : (((factors p).get i di).first:ℚ) ≤
      ↑(((factors p).get i di).first-k*(reach p di):ℕ) + ↑(k*(reach p di):ℕ) := by
    exact_mod_cast (show ((factors p).get i di).first ≤
      ((factors p).get i di).first-k*(reach p di)+k*(reach p di) by omega)
  rw [Nat.cast_mul] at m
  linarith only [m]

theorem translated_bound (hp : special p) (h : Table.listed j i) (v : V.At s (x-1)) (u : s≤1) :
    V.At (i*s) (Packet.eval x (Table.row j i)) := by
  rw [eval_at x h]
  apply boundEval _ v
  intro k hk
  rw [length_of hp h] at hk
  have f := (Bool.and_eq_true_iff.mp (expansion_verified h hp false).2.1).2
  have e := List.all_eq_true.mp f k (List.mem_range.mpr hk)
  apply (enough V e).weaken
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : k ≤ i)]
  have d : (k:ℚ) ≤ i := by exact_mod_cast Nat.le_of_lt_succ hk
  nlinarith

theorem endpoint_unit (hp : special p) (h : Table.listed j i) :
    ¬p∣Table.val (Table.row j i) 0 ∧ ¬p∣Table.val (Table.row j i) i ∧
      Table.val (table j i) i=Table.val (Table.row j i) i := by
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp (expansion_verified h hp false).2.1).1
  exact ⟨fun d => e.1 (Nat.mod_eq_zero_of_dvd d),
    fun d => e.2.1 (Nat.mod_eq_zero_of_dvd d),e.2.2⟩

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open PrimeVal
variable {p j i : ℕ} {E : Type} [Field E] {V : PrimeVal E p} {x : E} {s t : ℚ}

theorem backward_eval (h : Table.listed j i) (ne : x ≠ 0) :
    Packet.eval x (Table.row j i).reverse = Packet.eval x⁻¹ (Table.row j i)*x^i := by
  rw [Packet.eval_eq,Packet.eval_eq,Table.reverse]
  have f := Table.scale x⁻¹ 1 x (Table.row j i)
  rw [inv_mul_cancel₀ ne,one_mul,Table.row_length h,Nat.add_sub_cancel] at f
  exact f

theorem flip_depth (v : V.At t (x-1)) (u : V.ν x=0) : V.At t (x⁻¹-1) := by
  rw [PrimeVal.At,← one_div,V.ratio_depth u,V.volte]
  exact v

theorem weighted_coord (h : Table.listed j i) (u : V.ν x=0) (v : V.At t (x^12-1))
    (f : ∀ y, V.At t (y-1) → V.At s (Packet.eval y (Table.row j i))) :
    V.At s (pair j i x).1 ∧ V.At s (pair j i x).2 := by
  have g : V.ν (x^12)=0 := by rw [V.ν.map_pow,u,nsmul_zero]
  have x0 := (show V.At 0 x from (V.unit u).ge)
  refine ⟨(f _ v).left (x0.pow0 _),?_⟩
  change V.At s (Packet.eval (x^12) (Table.row j i).reverse)
  rw [backward_eval h (V.nz (V.unit g))]
  exact (f _ (flip_depth v g)).right ((x0.pow0 _).pow0 _)

theorem high_vertical (hp : special p) (di : Bool) (h : Table.listed j i) (b : Bool)
    (u : V.ν x=0) (v : V.At ((reach p di:ℚ)/60) (x^12-1)) :
    V.At ((((factors p).get i di).first:ℚ)/60) (splitRow true b j i x).1 := by
  have f := weighted_coord h u v (s:=((factors p).get i di).first/60)
    (fun _ hy => vertical hp di h hy)
  cases b
  · exact f.2
  · exact f.1

theorem cold_content (hp : special p) (h : Table.listed j i) (b : Bool)
    (u : V.ν x=0) (v : V.At t (x^12-1)) (ht : t≤1) :
    V.At (i*t) (splitRow true b j i x).1 ∧ V.At (i*t) (splitRow true b j i x).2 := by
  have f := weighted_coord h u v (s:=i*t) (fun _ hy => translated_bound hp h hy ht)
  cases b
  · exact ⟨f.2,f.1.sub f.2⟩
  · exact ⟨f.1,f.2.sub f.1⟩

theorem coeff_zero (hp : special p) (h : Table.listed j i) {l : ℕ} (hl : l < i) :
    p ∣ Table.val (table j i) l := by
  have f := (Bool.and_eq_true_iff.mp (expansion_verified h hp false).2.1).2
  have e := List.all_eq_true.mp f l (List.mem_range.mpr (by omega))
  have q : p^((60*(i-l)+59)/60) ∣ Table.val (table j i) l :=
    Nat.dvd_of_mod_eq_zero (by simpa [ordEnough,Table.val] using e)
  exact (dvd_pow_self p (by omega : (60*(i-l)+59)/60 ≠ 0)).trans q

theorem red_eval (hp : special p) (h : Table.listed j i) (v : V.At 0 x)
    {d : ℚ} (a : 0<d) (b : d≤1) :
    V.red d (Packet.eval x (Table.row j i)) =
      (Table.val (Table.row j i) i:V.residue d)*(V.red d x-1)^i := by
  let : CharP (V.residue d) p := V.char a b
  rw [eval_at x h,(V.red_packet d (v.sub V.at_one) _).2,V.red_sub d v V.at_one,V.red_one,
    Packet.eval_eq,Table.expand,length_of hp h,Finset.sum_eq_single_of_mem i (by simp)]
  · rw [(endpoint_unit hp h).2.2,one_pow,mul_one]
  · intro k hk ne
    have u : k < i := by rw [Finset.mem_range] at hk;omega
    rw [(CharP.cast_eq_zero_iff _ p _).mpr (coeff_zero hp h u),zero_mul,zero_mul]

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost
open PrimeVal
variable {p j i : ℕ} {E : Type} [Field E] {V : PrimeVal E p}
    {x : E} {s t : ℚ}

theorem value_head (v : V.ν x=s) (a : 0<s)
    {q : List ℕ} (h : ¬p∣Table.val q 0) : V.ν (Packet.eval x q)=0 := by
  cases q with
  | nil => exact (h (dvd_zero p)).elim
  | cons y l =>
    have g : V.ν (y:E)=0 := V.abs_unit h
    have u := (V.red_packet 1 ((show V.At s x from v.ge).weaken a.le) l).1
    have k := (show V.At s x from v.ge).right u
    rw [Packet.eval,V.ν.map_add_eq_of_lt_left (by
      rw [g];exact lt_of_lt_of_le (by exact_mod_cast a : (0:WithTop ℚ)<s) k),g]

theorem at_pole (hp : special p) (h : Table.listed j i)
    (v : V.ν x=s) (a : 0<s) :
    V.ν (pair j i x).1 = ((j*s:ℚ):WithTop ℚ) ∧ V.ν (pair j i x).2=0 := by
  have u := V.pow v 12
  have b : 0 < ((12:ℕ):ℚ)*s := by positivity
  have f := endpoint_unit hp h
  have r : Table.val (Table.row j i).reverse 0 = Table.val (Table.row j i) i := by
    rw [Table.val,List.getElem?_reverse (by rw [Table.row_length h];omega),
      Table.row_length h,Nat.add_sub_cancel,Nat.sub_zero]
    rfl
  constructor
  · have k := V.unit (value_head u b f.1)
    change V.ν (x^j * Packet.eval _ _) = _
    rw [V.mul (V.pow v j) k,add_zero]
  · exact value_head u b (by rw [r];exact f.2.1)

theorem at_root {b : Bool} (hp : special p) (hj : j∈names)
    (v : V.ν (x-1)=t) (a : 0<t) :
    V.ν (splitRow true b j 0 x).1=0 ∧ V.ν (splitRow true b j 0 x).2=t := by
  have f : ¬p∣j := by
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hp with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  have u := close_power v a f
  have r : V.ν (x^j)=0 := by rw [V.ν.map_pow,close_value v a,nsmul_zero]
  have h : Table.row j 0=[1] := by
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> rfl
  cases b <;> simp [splitRow,pair,turn,h,Packet.trail,Packet.lead,Packet.eval,r,u]
  rw [V.volte,u]

end ABC3.Twelve.FiniteCost

