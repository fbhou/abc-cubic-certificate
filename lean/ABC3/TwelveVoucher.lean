import ABC3.TwelveTable
/-! Coefficient certificates for dominance by the Frobenius of a row.
Both coordinates use the same polynomial multiplier. The check scales
by one nonzero residue, and never divides a polynomial value. -/

namespace ABC3.Twelve.Packet
variable {R : Type} [CommRing R] {p q : ℕ}
def eval (x : R) : List ℕ → R
 | [] => 0
 | m::ms => m + x*eval x ms

def scaled (k : ℕ) (g : List ℕ) := g.map (k*·)

def spread (q : ℕ) (g : List ℕ) : List ℕ → List ℕ
 | [] => []
 | [m] => scaled m g
 | m::k::ks => scaled m g ++ List.replicate (q-g.length) 0 ++ spread q g (k::ks)

def expand (q a b : ℕ) (g low : List ℕ) :=
  List.replicate a 0 ++ spread q g low ++ List.replicate b 0

def check (p q k a b : ℕ) (g high low : List ℕ) :=
  decide ((high.map fun m => k*m%p)=(expand q a b g low).map (·%p))

theorem eval_scaled (x : R) (k : ℕ) (g : List ℕ) :
    eval x (scaled k g) = k*eval x g := by
  induction g with
  | nil => simp [scaled,eval]
  | cons a g ih =>
    unfold scaled at *
    rw [List.map_cons,eval,eval,ih,Nat.cast_mul];ring

theorem eval_append (x : R) (g h : List ℕ) :
    eval x (g++h)=eval x g+x^g.length*eval x h := by
  induction g with
  | nil => simp [eval]
  | cons a g ih => rw [List.cons_append,eval,ih,List.length_cons,eval,pow_succ];ring

theorem eval_zero (x : R) (n : ℕ) :
    eval x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,eval,ih];simp

theorem eval_spread (x : R) {g : List ℕ} (h : g.length≤q) (l : List ℕ) :
    eval x (spread q g l)=eval x g * eval (x^q) l := by
  induction l with
  | nil => simp [spread,eval]
  | cons a l ih =>
    cases l with
    | nil => rw [spread,eval_scaled,eval,eval];ring
    | cons b l =>
      rw [spread,eval_append,eval_append,eval_scaled,eval_zero,ih,
        List.length_append,List.length_replicate,
        show eval (x^q) (a::b::l)=a+x^q*eval (x^q) (b::l) from rfl]
      simp only [scaled,List.length_map,Nat.add_sub_of_le h]
      ring

theorem eval_expand (x : R) {g : List ℕ} (h : g.length≤q) (l : List ℕ) (a b : ℕ) :
    eval x (expand q a b g l)=x^a * eval x g * eval (x^q) l := by
  rw [expand,eval_append,eval_append,eval_zero,eval_zero,eval_spread x h,List.length_replicate]
  ring

theorem eval_mod [CharP R p] (x : R) (l : List ℕ) :
    eval x (l.map (·%p))=eval x l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,eval,eval,ih,← CharP.cast_eq_mod R p a]

theorem certified [CharP R p] {k a b : ℕ} {g high low : List ℕ}
    (w : g.length≤q) (h : check p q k a b g high low) (x : R) :
    k*eval x high=x^a*eval x g*eval (x^q) low := by
  rw [← eval_scaled,← eval_expand x w _ _ b,← eval_mod (p:=p),← eval_mod (p:=p) x (expand q a b g low)]
  have e : (scaled k high).map (·%p)=(expand q a b g low).map (·%p) := by
    rw [scaled,List.map_map];exact of_decide_eq_true h
  rw [e]

end ABC3.Twelve.Packet

namespace ABC3.Twelve.Packet
def head (r : List ℕ) := r[0]?.getD 0

def reverseIf (b : Bool) (l : List ℕ) := if b then l.reverse else l

def offset (q j y : ℕ) := (q*y+j)/12

def core (q j i y r : ℕ) (d : Bool) (H : List ℕ) :=
  (H.drop (if d then 0 else offset q j y)).take (i+1-(q*r+offset q j y))

def valid (p q j i y r : ℕ) (d : Bool) (H L : List ℕ) : Bool :=
  let g := core q j i y r d H
  let k := head (reverseIf d L)
  let a := if d then 0 else offset q j y
  let b := if d then offset q j y else 0
  decide (g.length≤q ∧ k%p ≠ 0 ∧ (if d then 12*offset q j y = j+q*y
    else 12*offset q j y+j=q*y)) &&
    check p q k a b g H (reverseIf d L) &&
    check p q k b a g H.reverse (reverseIf d L.reverse)

def lead {R : Type} [CommRing R] (j : ℕ) (a : List ℕ) (x : R) :=
  x^j * eval (x^12) a
def trail {R : Type} [CommRing R] (a : List ℕ) (x : R) :=
  eval (x^12) a.reverse

def cofactor {R : Type} [CommRing R] (q j i y r : ℕ) (d : Bool) (H : List ℕ) (x : R) :=
  x^(if d then j else 0) * eval (x^12) (core q j i y r d H)

variable {R : Type} [CommRing R] {p q j i y r : ℕ} {d : Bool} {H L : List ℕ}
theorem nonzero (h : valid p q j i y r d H L) : head (reverseIf d L)%p ≠ 0 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2.1

theorem factor [CharP R p] (h : valid p q j i y r d H L) (x : R) :
    let k : R := head (reverseIf d L)
    let c := cofactor q j i y r d H x
    k*lead j H x = c*(if d then trail L (x^q) else lead y L (x^q)) ∧
    k*trail H x = c*(if d then lead y L (x^q) else trail L (x^q)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨w,_,m⟩,a⟩,b⟩ := h
  have u := certified w a (x^12)
  have v := certified w b (x^12)
  unfold cofactor lead trail
  dsimp only
  rw [mul_left_comm (↑(head (reverseIf d L))) (x^j),u,v,
    ← pow_mul x q y,pow_right_comm x 12 q]
  cases d
  · simp only [Bool.false_eq_true,ite_false,reverseIf,pow_zero,one_mul,← pow_mul x 12] at m ⊢
    rw [← m,pow_add]
    constructor <;> ring
  · simp only [ite_true,reverseIf,List.reverse_reverse,← pow_mul x 12] at m ⊢
    rw [m,pow_add]
    constructor <;> ring

end ABC3.Twelve.Packet

/-! Witnesses for the ordinary-prime bonuses. Every witness must cover
the entire high interval in each schedule which uses its index. -/
namespace ABC3.Twelve

structure Voucher where
  p : ℕ
  lag : ℕ
  y : ℕ
  r : ℕ
  swap : Bool
  deriving DecidableEq,Repr

namespace Profile

def start (B : Profile) (j i : ℕ) := 2400*i + j*200 + B.trim*i
def stop (B : Profile) (j i : ℕ) := 2400*(i+1) - j*200 - B.trim*i

end Profile

namespace Voucher

def q (a : Voucher) := a.p^a.lag
def covers (a : Voucher) (B : Profile) (j i : ℕ) :=
  i ≤ B.depth j → a.r ≤ B.depth a.y ∧ a.q * B.start a.y a.r ≤ B.start j i ∧
    B.stop j i ≤ a.q * B.stop a.y a.r

instance decidableCovers (a : Voucher) (B : Profile) (j i : ℕ) :
    Decidable (a.covers B j i) := by unfold covers;infer_instance

def permitted (a : Voucher) (j i : ℕ) :=
  5≤a.p ∧ a.p≤72 ∧ a.p.Prime ∧ 0<a.lag ∧ (j≠1 ∨ i≠0) ∧ Table.listed a.y a.r ∧
  (if a.swap then 12∣j+a.y*a.q else j%12=a.y*a.q%12) ∧
  2*i+3 ≤ a.q*(2*a.r+1) ∧ a.covers .first j i ∧ a.covers .second j i

instance decidablePermitted (a : Voucher) (j i : ℕ) :
    Decidable (a.permitted j i) := by unfold permitted Table.listed;infer_instance

def valid (j i : ℕ) (a : Voucher) : Bool :=
  decide (a.permitted j i) && Packet.valid a.p a.q j i a.y a.r a.swap
    (Table.row j i) (Table.row a.y a.r)

def group (j i : ℕ) (L : List Voucher) : Bool :=
  decide ((L.map Voucher.p).Nodup) && L.all (valid j i)

theorem validated {j i : ℕ} {L : List Voucher} {a : Voucher}
    (good : group j i L) (h : a∈L) :
    a.permitted j i ∧ Packet.valid a.p a.q j i a.y a.r a.swap
      (Table.row j i) (Table.row a.y a.r) := by
  have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 a h
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using q

end Voucher

end ABC3.Twelve

