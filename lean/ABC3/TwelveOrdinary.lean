import ABC3.TwelveReward
import ABC3.TwelveCards
namespace ABC3.Twelve
open ABC3.Directed Real
namespace Voucher
def primes (d : Strip) := (offers d.j d.i).map Voucher.p
def cash (d : Strip) :=
  (mulRat (fastLog (primes d).prod 1) (d.k*200*(d.h-d.l)) (d.l*d.h)).lo
def totalCash (P : Profile) := (P.all.map cash).sum

noncomputable section

def reward (d : Strip) (p : ℕ) : ℝ :=
  if p∈primes d then d.mass else 0

theorem primes_nodup {P : Profile} {d : Strip} (h : d∈P.all) :
    (primes d).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (correct (Table.strip_listed P h))).1

theorem primes_good {P : Profile} {d : Strip} (h : d∈P.all)
    {p : ℕ} (u : p∈primes d) : p.Prime ∧ p≤72 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp u
  obtain ⟨_,v,t,_⟩ := (validated (correct (Table.strip_listed P h)) ha).1
  exact ⟨t,v⟩

theorem log_product (l : List ℕ) (h : ∀ p∈l, 0<p) :
    0<l.prod ∧ log l.prod=(l.map fun p : ℕ => log (p:ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have a0 := h a List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.prod_cons,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),c,
      List.map_cons,List.sum_cons]
    exact ⟨by positivity,rfl⟩

theorem sum_reward {P : Profile} {d : Strip} (hd : d∈P.all) (A : Finset ℕ)
    (hs : ∀ p, p.Prime → p≤72 → p ∈ A) :
    ∑ p∈A, log p * reward d p = log (primes d).prod * d.mass := by
  have sub : (primes d).toFinset ⊆ A := by
    intro n h
    have q := primes_good hd (List.mem_toFinset.mp h)
    exact hs n q.1 q.2
  rw [← Finset.sum_subset sub (f:=fun p : ℕ => log p*reward d p)
    (fun p _ h => by simp [reward,mt List.mem_toFinset.mpr h])]
  obtain ⟨_,e⟩ := log_product (primes d) (fun _ hp => (primes_good hd hp).1.pos)
  rw [List.sum_toFinset _ (primes_nodup hd),e,← List.sum_map_mul_right]
  congr 1
  exact List.map_congr_left (fun p h => by rw [reward,ite_eq_left h])

theorem cash_lower {P : Profile} {d : Strip} (h : d∈P.all) :
    (cash d:ℝ) ≤ S*(log (primes d).prod * d.mass) := by
  have a := (P.band_info d h).1
  have b := (P.band_info d h).2.1
  have c := a.trans b
  have v := (log_product (primes d) (fun _ hp => (primes_good h hp).1.pos)).1
  have e := (has_fast v (show 0<1 by decide)).mulRat (d.k*200*(d.h-d.l)) (Nat.mul_pos a c)
  apply le_trans e.1
  apply le_of_eq
  rw [Nat.cast_one,div_one,Nat.cast_mul,Nat.cast_sub b.le,Nat.cast_mul,Nat.cast_mul,Strip.mass]
  push_cast
  field_simp

end
end Voucher

noncomputable def bonus (P : Profile) (p : ℕ) :=
  (P.all.map fun d => Voucher.reward d p).sum

theorem finset_list (L : List Strip) (A : Finset ℕ) :
    (∑ p∈A, log p * (L.map fun d => Voucher.reward d p).sum) =
    (L.map fun d => ∑ p∈A, log p * Voucher.reward d p).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]

theorem bonus_sum (P : Profile) (A : Finset ℕ)
    (hs : ∀ p, p.Prime → p≤72 → p ∈ A) :
    (Voucher.totalCash P:ℝ) ≤ S*(∑ p∈A, log p * bonus P p) := by
  unfold bonus
  rw [finset_list,← List.sum_map_mul_left,Voucher.totalCash,Int.cast_list_sum,List.map_map]
  apply List.sum_le_sum
  intro d h
  rw [Voucher.sum_reward h A hs]
  exact Voucher.cash_lower h

end ABC3.Twelve

namespace ABC3.Twelve
open scoped Classical

theorem entitled {B : Profile} {d : Strip} (hd : d∈B.all)
    {p : ℕ} (h : p∈Voucher.primes d) : Earns p d := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨a,rfl,Voucher.validated (Voucher.correct (Table.strip_listed B hd)) ha⟩

theorem bonus_small (B : Profile) {p : ℕ} (h : p<5) : bonus B p=0 := by
  unfold bonus
  have z : B.all.map (fun d => Voucher.reward d p)=B.all.map (fun _ => (0:ℝ)) := by
    refine List.map_congr_left ?_
    intro d hd
    have u : p∉Voucher.primes d := by
      intro e
      obtain ⟨a,rfl,q,_⟩ := entitled hd e
      exact h.not_ge q.1
    exact ite_eq_right u
  rw [z];simp

theorem ordinary_closed (B : Profile) {p : ℕ} (hp : 5≤p) (u : Demand) (h : u.valid) :
    u.localBounds B p (bonus B p) u.reference := by
  have a : bonus B p=bonusMass B (fun d => p∈Voucher.primes d) := by
    simp only [bonus,bonusMass,Voucher.reward]
    congr 1
    apply List.map_congr_left
    intro d _
    by_cases hd : p∈Voucher.primes d <;> simp [hd]
  rw [a]
  exact ordinary_request _ hp (fun _ hd t => entitled hd t) u h

theorem local_split (B : Profile)
    (small : ∀ p, p=2 ∨ p=3 → ∀ g : Demand, g.valid → ∃ q, g.localBounds B p 0 q) :
    LocalBounds B (bonus B) := by
  intro p hp g hg
  by_cases h : 5≤p
  · exact ⟨_,ordinary_closed B h g hg⟩
  rw [bonus_small B (by omega)]
  exact small p (by rcases small_or_large hp with z|z|z <;> tauto) g hg

end ABC3.Twelve

