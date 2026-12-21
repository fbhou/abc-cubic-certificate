import ABC3.TwelveFactors

namespace ABC3.Twelve.FiniteCost
deriving instance DecidableEq for Band
deriving instance DecidableEq for Charge

def order (second : Bool) (j : Nat) : List Band :=
  if j=1 then
    let w := if second then 570 else 460
    let v := if second then 384 else 236
    [⟨1,0,1,200,1200-w⟩,⟨1,0,2,1200-w,1200-v⟩,⟨1,0,3,1200-v,1200+v⟩,
     ⟨1,0,2,1200+v,1200+w⟩,⟨1,0,1,1200+w,2200⟩]
  else [⟨j,0,1,j*200,2400-j*200⟩]

def more (second : Bool) (j : Nat) :=
  (List.range (maxIndex second j)).map fun r =>
    let k := r+1
    Band.mk j k 1 (2400*k+j*200+trimming second*k) (2400*(k+1)-j*200-trimming second*k)

def program (second : Bool) :=
  [1,5].flatMap fun j => order second j ++ more second j

def Book.scheduled (u : Book) (second di : Bool) :=
  decide (u.rows.map Plan.band = program second) &&
  u.rows.all fun r => decide (r.grade=(factors u.gear.p).get r.band.i di)

def Grant.scheduled (u : Grant) (second : Bool) :=
  decide (u.second=second ∧ u.rows.map FixedRow.band=program second)

structure Moving (second di : Bool) where
  body : Book
  scheduled : body.scheduled second di

structure Still (second : Bool) where
  body : Grant
  scheduled : body.scheduled second

inductive Certificate (second di : Bool)
  | moving (m : Moving second di)
  | still (f : Still second)

def Certificate.price {second di : Bool} : Certificate second di → Int
  | moving m => m.body.price
  | still f => f.body.price

end ABC3.Twelve.FiniteCost

namespace ABC3.Twelve.FiniteCost

inductive Docket (s : Bool)
  | active (di : Bool) (b : Moving s di)
  | fixed (f : Still s)

end ABC3.Twelve.FiniteCost

