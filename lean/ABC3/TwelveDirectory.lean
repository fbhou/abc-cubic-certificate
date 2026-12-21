import ABC3.TwelveLedger0_2
import ABC3.TwelveLedger0_3
import ABC3.TwelveLedger1_2
import ABC3.TwelveLedger1_3
namespace ABC3.Twelve.Directory
def pick : (s : Bool) → Nat → Nat → Nat → Option (FiniteCost.Docket s)
  | false, 2 => pick0_2
  | false, 3 => pick0_3
  | true, 2 => pick1_2
  | true, 3 => pick1_3
  | _, _ => fun _ _ => none
end ABC3.Twelve.Directory
