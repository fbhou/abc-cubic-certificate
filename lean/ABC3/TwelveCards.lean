import ABC3.TwelveVoucher
namespace ABC3.Twelve.Voucher
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def offers : ℕ → ℕ → List Voucher
  | 1,0 => []
  | 1,1 => [⟨11,1,1,0,true⟩,⟨13,1,1,0,false⟩]
  | 1,2 => [⟨5,2,1,0,false⟩,⟨11,1,1,0,true⟩,⟨13,1,1,0,false⟩,⟨23,1,1,0,true⟩]
  | 1,3 => [⟨5,2,1,0,false⟩,⟨11,1,1,0,true⟩,⟨13,1,1,0,false⟩,⟨23,1,1,0,true⟩,⟨37,1,1,0,false⟩]
  | 1,4 => [⟨5,2,1,0,false⟩,⟨7,2,1,0,false⟩,⟨11,1,1,0,true⟩,⟨13,1,1,0,false⟩,⟨23,1,1,0,true⟩,⟨37,1,1,0,false⟩,⟨47,1,1,0,true⟩]
  | 1,5 => [⟨5,2,1,0,false⟩,⟨7,2,1,0,false⟩,⟨13,1,1,0,false⟩,⟨23,1,1,0,true⟩,⟨37,1,1,0,false⟩,⟨47,1,1,0,true⟩,⟨59,1,1,0,true⟩,⟨61,1,1,0,false⟩]
  | 5,0 => [⟨5,1,1,0,false⟩]
  | 5,1 => [⟨5,1,1,0,false⟩,⟨7,1,1,0,true⟩,⟨17,1,1,0,false⟩]
  | _,_ => []

theorem correct {j i : ℕ} (h : Table.listed j i) : group j i (offers j i) :=
  Table.check_at (f:=fun a b => group a b (offers a b)) h
    (by decide +kernel) (by decide +kernel)

end ABC3.Twelve.Voucher
