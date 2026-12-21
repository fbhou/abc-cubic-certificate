import ABC3.SieveRadical
namespace ABC3.Sieve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem prim_eq : prim = primorial 4096 := by
  rw [← Fast.primorial_exact]
  decide +kernel

end ABC3.Sieve
