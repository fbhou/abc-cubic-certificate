import ABC3.Saturation
namespace ABC3

/-- A bounded interval for 1024 log₂ p, or a lower bound for all p ≥ 11. -/
inductive Zone where
  | fixed (e lo hi : ℤ)
  | large

def ok (B D m : ℕ) (v : ℤ) : Zone → Bool
  | .fixed e lo hi =>
    let lin := (D:ℤ)*v - 5*(B:ℤ)*(m-1:ℕ)
    decide ((e+B)*1024 ≤ v*lo ∧ (e+B)*1024 ≤ v*hi) ||
    (decide (m < 120) && decide (D*e*1024 ≤ lin*lo ∧ D*e*1024 ≤ lin*hi))
  | .large => decide (B*10 ≤ v*31) ||
    (decide (m < 120) && decide (5*(B:ℤ)*(m-1:ℕ) ≤ D*v))

def checked (B D : ℕ) (z : Zone) : ℕ → List ℤ → Bool
  | m, [] => decide (m = 121)
  | m, v::vs => ok B D m v z && checked B D z (m+1) vs

theorem checked_at {B D : ℕ} {z : Zone} (vs : List ℤ) (m k : ℕ)
    (h : checked B D z m vs) (hk : m + k ≤ 120) :
    ok B D (m+k) (vs[k]?.getD 0) z := by
  induction vs generalizing m k with
  | nil => simp [checked] at h; omega
  | cons v vs ih =>
    simp only [checked, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simpa only [List.getElem?_cons_succ, show m+1+k=m+k.succ by omega] using
        ih (m+1) k h.2 (by omega)

def lookup (vs : List ℤ) (m : ℕ) := vs[min m 120 - 1]?.getD 0

theorem checked_lookup {B D : ℕ} {z : Zone} {vs : List ℤ} {m : ℕ}
    (h : checked B D z 1 vs) (hm : 0 < m) : ok B D (min m 120) (lookup vs m) z := by
  have h' := checked_at vs 1 (min m 120 - 1) h (by omega)
  rwa [show 1 + (min m 120 - 1) = min m 120 by omega] at h'

private theorem endpoints {w k l r : ℤ} {x : ℝ}
    (hl : (l:ℝ) ≤ x) (hr : x ≤ (r:ℝ)) (h : k ≤ w*l ∧ k ≤ w*r) :
    (k:ℝ) ≤ (w:ℝ)*x := by
  rcases le_total 0 (w:ℝ) with h'|h'
  · exact le_trans (by exact_mod_cast h.1 : (k:ℝ) ≤ (w:ℝ)*(l:ℝ)) (mul_le_mul_of_nonneg_left hl h')
  · exact le_trans (by exact_mod_cast h.2 : (k:ℝ) ≤ (w:ℝ)*(r:ℝ)) (mul_le_mul_of_nonpos_left hr h')

private theorem linear {B D m p : ℕ} {v e : ℝ} (hD : 0 < D)
    (h : D*e ≤ ((D:ℝ)*v - 5*(B:ℝ)*((m:ℝ)-1)) * bits p) :
    e + charge B D p m ≤ v * bits p := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  unfold charge
  refine le_trans (add_le_add_right (min_le_right _ _) _) ?_
  rw [← le_sub_iff_add_le']
  field_simp
  linarith

theorem fixed_sound {B D m p : ℕ} {v e l u : ℤ}
    (hD : 0 < D) (hm : 0 < m)
    (lo : (l:ℝ) ≤ 1024*bits p) (hi : 1024*bits p ≤ (u:ℝ))
    (h : ok B D (min m 120) v (.fixed e l u)) :
    e + charge B D p m ≤ (v:ℝ) * bits p := by
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hlt,h⟩
  · have hh := endpoints lo hi h
    push_cast at hh
    exact le_trans (add_le_add_right (min_le_left _ _) _) (by linarith)
  · rw [show min m 120=m by omega] at h
    have hh := endpoints lo hi h
    push_cast [Nat.cast_sub (show 1 ≤ m from hm)] at hh
    apply linear hD
    linarith

theorem large_sound {B D m p : ℕ} {v : ℤ}
    (hD : 0 < D) (hm : 0 < m) (hl : 31 ≤ 10 * bits p)
    (h : ok B D (min m 120) v .large) :
    0 + charge B D p m ≤ (v:ℝ) * bits p := by
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hlt,h⟩
  · have hh : (B:ℝ)*10 ≤ (v:ℝ)*31 := by exact_mod_cast h
    have hv : (0:ℝ) ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) B]
    rw [zero_add]
    exact le_trans (min_le_left _ _) (by linarith [mul_le_mul_of_nonneg_left hl hv])
  · rw [show min m 120=m by omega] at h
    have hh : 5*(B:ℝ)*((m-1:ℕ):ℝ) ≤ (D:ℝ)*(v:ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hm, Nat.cast_one] at hh
    apply linear hD
    rw [mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hh) (by linarith)

theorem logBox {l p u : ℕ} (hp : 0 < p) (left : 2^l ≤ p^1024) (right : p^1024 ≤ 2^u) :
    (l:ℝ) ≤ 1024 * bits p ∧ 1024 * bits p ≤ (u:ℝ) := by
  have a := bits_mono (by positivity) left
  have b := bits_mono (pow_pos hp _) right
  norm_num at a b
  exact ⟨a,b⟩

theorem log3 : (1623:ℝ) ≤ 1024*bits 3 ∧ 1024*bits 3 ≤ 1624 := by
  simpa using logBox (l:=1623) (p:=3) (u:=1624) (by decide) (by decide +kernel) (by decide +kernel)
theorem log5 : (2377:ℝ) ≤ 1024*bits 5 ∧ 1024*bits 5 ≤ 2378 := by
  simpa using logBox (l:=2377) (p:=5) (u:=2378) (by decide) (by decide +kernel) (by decide +kernel)
theorem log7 : (2874:ℝ) ≤ 1024*bits 7 ∧ 1024*bits 7 ≤ 2875 := by
  simpa using logBox (l:=2874) (p:=7) (u:=2875) (by decide) (by decide +kernel) (by decide +kernel)

theorem logLarge {p : ℕ} (hp : 9 ≤ p) : 31 ≤ 10 * bits p := by
  have h : 2^31 ≤ p^10 := le_trans (by decide : 2^31 ≤ (9:ℕ)^10) (Nat.pow_le_pow_left hp 10)
  have a := bits_mono (by positivity) h
  rw [bits_pow, bits_pow,bits_two] at a
  norm_num at a
  exact a
end ABC3

