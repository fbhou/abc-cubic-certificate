import ABC3.TwelveValuation

namespace ABC3.Twelve
open PrimeVal

def conductor (p : ℕ) := if p=2 then 3 else if p=3 then 4 else 12
def ram (p : ℕ) := if p=2 ∨ p=3 then 2 else 1
def step (p : ℕ) : ℚ := 1 / ram p
def delta (p : ℕ) : ℚ := if p=2 then 1 else step p

theorem small_or_large {p : ℕ} (hp : p.Prime) : p=2 ∨ p=3 ∨ 5 ≤ p := by
  have : ∀ n : Fin 5, Nat.Prime n.val → n.val=2 ∨ n.val=3 := by decide
  by_cases h : 5 ≤ p
  · exact .inr (.inr h)
  rcases this ⟨p,by omega⟩ hp with a|a <;> simp_all

theorem ram_spec {p : ℕ} (_hp : p.Prime) : 0 < ram p ∧ ram p ≤ 2 ∧ 0<step p ∧ step p ≤ 1 := by
  unfold step ram
  split_ifs <;> norm_num

theorem conductor_spec {p : ℕ} (hp : p.Prime) :
    2 < conductor p ∧ conductor p ∣ 12 ∧ ¬p∣conductor p := by
  rcases small_or_large hp with rfl|rfl|h
  all_goals try decide
  have n : ¬p∣12 := by
    rw [show 12=2*(2*3) by rfl,hp.dvd_mul,hp.dvd_mul]
    rintro (ha|ha|ha) <;> have := Nat.le_of_dvd (by decide) ha <;> omega
  simpa [conductor,show p≠2 by omega, show p≠3 by omega]

theorem large_step {p : ℕ} (hp : 5≤p) : step p=1 ∧ conductor p=12 ∧ ram p=1 := by
  simp [step,ram,conductor,show p≠3 by omega,show p≠2 by omega]

theorem small_step {p : ℕ} (hp : p=2 ∨ p=3) :
    step p = 1/2 ∧ ram p=2 := by
  rcases hp with rfl|rfl <;> norm_num [step,ram]

variable {E : Type} [Field E] {z : E}

theorem trace_square (h : IsPrimitiveRoot z 12) : traceCoord z^2=3 := by
  have hz := h.ne_zero (by decide)
  unfold traceCoord
  field_simp
  linear_combination phi12 h

theorem trace_unit (V : PrimeVal E 2) (h : IsPrimitiveRoot z 12) :
    V.ν (traceCoord z)=0 := by
  have w := V.root (x:=traceCoord z) (n:=2) (by decide)
    (show V.ν (traceCoord z^2)=((0:ℚ):WithTop ℚ) by
      rw [trace_square h];simpa using V.of_not_dvd (n:=3) (by decide))
  simpa using w

theorem plus_trace (V : PrimeVal E 2) (h : IsPrimitiveRoot z 12) :
    V.ν (1+traceCoord z)=((1/2:ℚ):WithTop ℚ) := by
  have v : V.ν 2=((1:ℚ):WithTop ℚ) := by simpa using V.norm
  have u : V.ν (2+traceCoord z)=0 := by
    rw [V.ν.map_add_eq_of_lt_right,trace_unit V h]
    rw [v,trace_unit V h,← WithTop.coe_zero,WithTop.coe_lt_coe];norm_num
  have g := V.mul v (V.unit u)
  rw [show 2*(2+traceCoord z)=(1+traceCoord z)^2 by linear_combination -trace_square h, add_zero] at g
  simpa using V.root (by decide) g

namespace Cover
open NumberField
variable [NumberField E] {t : Triple} {τ : Test} (e : Cover E t τ)
theorem trace_mem : traceCoord e.ζ∈e.F := IntermediateField.mem_adjoin_simple_self ℚ _

theorem uniformizer {p : ℕ} (V : PrimeVal E p) :
    ∃ π ∈ e.F, V.ν π = (step p:WithTop ℚ) := by
  rcases small_or_large V.prime with rfl|rfl|h
  · exact ⟨_,e.F.add_mem e.F.one_mem e.trace_mem,by rw [(small_step (.inl rfl)).1,plus_trace V e.prim]⟩
  · refine ⟨_,e.trace_mem,?_⟩
    rw [(small_step (.inr rfl)).1]
    simpa using V.root (n:=2) (by decide)
      (show V.ν (traceCoord e.ζ ^ 2)=((1:ℚ):WithTop ℚ) by rw [trace_square e.prim]; simpa using V.norm)
  · exact ⟨(p:E),natCast_mem e.F p,by rw [(large_step h).1,V.norm]⟩
end Cover
end ABC3.Twelve
