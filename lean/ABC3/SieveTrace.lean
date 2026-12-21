import ABC3.SieveRun
namespace ABC3.Sieve

/-- Partial replays compose by joining the pending search stacks. -/
inductive Trace (T : List Key) (P : Prices) (z : Sector) : List State → List State → Prop where
  | replay (n word : Nat) {a b : List State} (h : run T P z n word a = some b) : Trace T P z a b
  | join {a b c : List State} : Trace T P z a b → Trace T P z b c → Trace T P z a c

def root (a b : Nat) : State := ⟨b,0,0,a*scale,b*scale,[]⟩

end ABC3.Sieve
