import ABC3.SieveBook
namespace ABC3.Sieve
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem approved_0 : (List.range' 0 25).all book.valid := by decide +kernel
theorem approved_25 : (List.range' 25 25).all book.valid := by decide +kernel
theorem approved_50 : (List.range' 50 25).all book.valid := by decide +kernel
theorem approved_75 : (List.range' 75 25).all book.valid := by decide +kernel
theorem approved_100 : (List.range' 100 25).all book.valid := by decide +kernel
theorem approved_125 : (List.range' 125 25).all book.valid := by decide +kernel
theorem approved_150 : (List.range' 150 25).all book.valid := by decide +kernel
theorem approved_175 : (List.range' 175 25).all book.valid := by decide +kernel
theorem approved_200 : (List.range' 200 25).all book.valid := by decide +kernel
theorem approved_225 : (List.range' 225 25).all book.valid := by decide +kernel
theorem approved_250 : (List.range' 250 25).all book.valid := by decide +kernel
theorem approved_275 : (List.range' 275 25).all book.valid := by decide +kernel
theorem approved_300 : (List.range' 300 25).all book.valid := by decide +kernel
theorem approved_325 : (List.range' 325 25).all book.valid := by decide +kernel
theorem approved_350 : (List.range' 350 25).all book.valid := by decide +kernel
theorem approved_375 : (List.range' 375 25).all book.valid := by decide +kernel
theorem approved_400 : (List.range' 400 25).all book.valid := by decide +kernel
theorem approved_425 : (List.range' 425 25).all book.valid := by decide +kernel
theorem approved_450 : (List.range' 450 1).all book.valid := by decide +kernel

end ABC3.Sieve
