import ABC3.SieveBook

namespace ABC3.Sieve

/-- To the left of the fifth endpoint only B, C and X are needed.
Every other ticket is replaced by an admissible one. -/
def earlyTicket (i : Nat) :=
  let d := book.data i
  if d.id < 6 then d else book.data 0

def early : Prices := {book with data := earlyTicket}

end ABC3.Sieve
