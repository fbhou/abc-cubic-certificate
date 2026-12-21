import ABC3.SieveSector
import ABC3.SieveTickets
import ABC3.SieveEarly

namespace ABC3.Sieve
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem all_tickets : book.good := by
  suffices h : (List.range book.count).all book.valid from
    fun i k => List.all_eq_true.mp h i (List.mem_range.mpr k)
  have e : List.range book.count =
    List.range' 0 25 ++
    List.range' 25 25 ++
    List.range' 50 25 ++
    List.range' 75 25 ++
    List.range' 100 25 ++
    List.range' 125 25 ++
    List.range' 150 25 ++
    List.range' 175 25 ++
    List.range' 200 25 ++
    List.range' 225 25 ++
    List.range' 250 25 ++
    List.range' 275 25 ++
    List.range' 300 25 ++
    List.range' 325 25 ++
    List.range' 350 25 ++
    List.range' 375 25 ++
    List.range' 400 25 ++
    List.range' 425 25 ++
    List.range' 450 1 := by decide +kernel
  rw [e]
  simp only [List.all_append,approved_0,approved_25,approved_50,approved_75,approved_100,approved_125,approved_150,approved_175,approved_200,approved_225,approved_250,approved_275,approved_300,approved_325,approved_350,approved_375,approved_400,approved_425,approved_450, Bool.true_and]

theorem early_valid : early.good := by
  intro i h
  change (earlyTicket i).valid (byId (earlyTicket i).id)
  simp only [earlyTicket]
  split
  · exact all_tickets i h
  · exact all_tickets 0 (by decide +kernel)

theorem book_bound : ∀ a : Fin book.count, (book.data a.val).id<8 := by decide +kernel
theorem early_bound (i : ℕ) : (earlyTicket i).id<6 := by
  simp only [earlyTicket]
  split
  next h => exact h
  next => decide +kernel

theorem row_ok_0 : rowOK 0 := by decide +kernel
theorem row_ok_1 : rowOK 1 := by decide +kernel
theorem row_ok_2 : rowOK 2 := by decide +kernel
theorem row_ok_3 : rowOK 3 := by decide +kernel
theorem row_ok_4 : rowOK 4 := by decide +kernel
theorem row_ok_5 : rowOK 5 := by decide +kernel
theorem row_ok_6 : rowOK 6 := by decide +kernel
theorem row_ok_7 : rowOK 7 := by decide +kernel

theorem each_row (i : ℕ) (h : i<8) : rowOK i := by
  interval_cases i
  · exact row_ok_0
  · exact row_ok_1
  · exact row_ok_2
  · exact row_ok_3
  · exact row_ok_4
  · exact row_ok_5
  · exact row_ok_6
  · exact row_ok_7

theorem full_kit : Basis book 8 :=
  ⟨all_tickets,rfl,fun i h => book_bound ⟨i,h⟩,each_row⟩

theorem short_kit : Basis early 6 :=
  ⟨early_valid,rfl,fun i _ => early_bound i,fun i h => each_row i (by omega)⟩

end ABC3.Sieve
