import ABC3.Charges
open UniqueFactorizationMonoid
namespace ABC3

structure TailRow where
  fee : ℤ
  drift : ℤ
  w : ℕ
  e : Reserves
  L : ℕ
  ba : ℕ
  bb : ℕ
  bc : ℕ
  a : Column
  b : Column
  c : Column

namespace TailRow
/-- The spectral contribution needed before any radical budget is applied. -/
def bound (r : TailRow) (t : Triple) : Prop :=
  r.a.cost r.w t.a + r.b.cost r.w t.b + r.c.cost r.w t.c ≤
    (r.fee : ℝ) + r.drift * bits t.c

end TailRow
end ABC3
