import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

theorem band36_4 : (List.range (Nat.sqrt (21618/4)+1)).all (Fast.cell 36 21618 4) := by
  rw [show Nat.sqrt (21618/4) = 73 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73] : List ℕ).all (Fast.cell 36 21618 4) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem part_5_6_0 : ((values 36 5 (2^36)).take 4).all (fun x => (values 36 6 (2^36)).all fun y => Fast.pair 36 21618 5 6 x y) := by decide +kernel
private theorem part_5_6_1 : (((values 36 5 (2^36)).drop 4).take 4).all (fun x => (values 36 6 (2^36)).all fun y => Fast.pair 36 21618 5 6 x y) := by decide +kernel
private theorem part_5_6_2 : ((((values 36 5 (2^36)).drop 4).drop 4).take 4).all (fun x => (values 36 6 (2^36)).all fun y => Fast.pair 36 21618 5 6 x y) := by decide +kernel
private theorem part_5_6_3 : ((((values 36 5 (2^36)).drop 4).drop 4).drop 4).all (fun x => (values 36 6 (2^36)).all fun y => Fast.pair 36 21618 5 6 x y) := by decide +kernel
private theorem pair_5_6 : Fast.cell 36 21618 5 6 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=4) part_5_6_0 ?_
  refine stitch36 (n:=4) part_5_6_1 ?_
  refine stitch36 (n:=4) part_5_6_2 ?_
  exact part_5_6_3
private theorem pair_5_7 : Fast.cell 36 21618 5 7 := by decide +kernel
private theorem pair_5_11 : Fast.cell 36 21618 5 11 := by decide +kernel
private theorem pair_5_13 : Fast.cell 36 21618 5 13 := by decide +kernel
private theorem part_5_14_0 : ((values 36 5 (2^36)).take 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 5 14 x y) := by decide +kernel
private theorem part_5_14_1 : ((values 36 5 (2^36)).drop 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 5 14 x y) := by decide +kernel
private theorem pair_5_14 : Fast.cell 36 21618 5 14 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=8) part_5_14_0 ?_
  exact part_5_14_1
private theorem pair_5_17 : Fast.cell 36 21618 5 17 := by decide +kernel
private theorem pair_5_19 : Fast.cell 36 21618 5 19 := by decide +kernel
private theorem pair_5_21 : Fast.cell 36 21618 5 21 := by decide +kernel
private theorem part_5_22_0 : ((values 36 5 (2^36)).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 5 22 x y) := by decide +kernel
private theorem part_5_22_1 : ((values 36 5 (2^36)).drop 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 5 22 x y) := by decide +kernel
private theorem pair_5_22 : Fast.cell 36 21618 5 22 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=10) part_5_22_0 ?_
  exact part_5_22_1
private theorem pair_5_23 : Fast.cell 36 21618 5 23 := by decide +kernel
private theorem part_5_26_0 : ((values 36 5 (2^36)).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 5 26 x y) := by decide +kernel
private theorem part_5_26_1 : ((values 36 5 (2^36)).drop 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 5 26 x y) := by decide +kernel
private theorem pair_5_26 : Fast.cell 36 21618 5 26 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_5_26_0 ?_
  exact part_5_26_1
private theorem pair_5_29 : Fast.cell 36 21618 5 29 := by decide +kernel
private theorem pair_5_31 : Fast.cell 36 21618 5 31 := by decide +kernel
private theorem pair_5_33 : Fast.cell 36 21618 5 33 := by decide +kernel
private theorem part_5_34_0 : ((values 36 5 (2^36)).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 5 34 x y) := by decide +kernel
private theorem part_5_34_1 : ((values 36 5 (2^36)).drop 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 5 34 x y) := by decide +kernel
private theorem pair_5_34 : Fast.cell 36 21618 5 34 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_5_34_0 ?_
  exact part_5_34_1
private theorem pair_5_37 : Fast.cell 36 21618 5 37 := by decide +kernel
private theorem pair_5_38 : Fast.cell 36 21618 5 38 := by decide +kernel
private theorem pair_5_39 : Fast.cell 36 21618 5 39 := by decide +kernel
private theorem pair_5_41 : Fast.cell 36 21618 5 41 := by decide +kernel
private theorem part_5_42_0 : ((values 36 5 (2^36)).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_1 : (((values 36 5 (2^36)).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_2 : ((((values 36 5 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_3 : (((((values 36 5 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_4 : ((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_5 : (((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_6 : ((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_7 : (((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_8 : ((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_9 : (((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_10 : ((((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_11 : (((((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_12 : ((((((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_13 : (((((((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem part_5_42_14 : (((((((((((((((values 36 5 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 5 42 x y) := by decide +kernel
private theorem pair_5_42 : Fast.cell 36 21618 5 42 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_5_42_0 ?_
  refine stitch36 (n:=1) part_5_42_1 ?_
  refine stitch36 (n:=1) part_5_42_2 ?_
  refine stitch36 (n:=1) part_5_42_3 ?_
  refine stitch36 (n:=1) part_5_42_4 ?_
  refine stitch36 (n:=1) part_5_42_5 ?_
  refine stitch36 (n:=1) part_5_42_6 ?_
  refine stitch36 (n:=1) part_5_42_7 ?_
  refine stitch36 (n:=1) part_5_42_8 ?_
  refine stitch36 (n:=1) part_5_42_9 ?_
  refine stitch36 (n:=1) part_5_42_10 ?_
  refine stitch36 (n:=1) part_5_42_11 ?_
  refine stitch36 (n:=1) part_5_42_12 ?_
  refine stitch36 (n:=1) part_5_42_13 ?_
  exact part_5_42_14
private theorem pair_5_43 : Fast.cell 36 21618 5 43 := by decide +kernel
private theorem pair_5_46 : Fast.cell 36 21618 5 46 := by decide +kernel
private theorem pair_5_47 : Fast.cell 36 21618 5 47 := by decide +kernel
private theorem pair_5_51 : Fast.cell 36 21618 5 51 := by decide +kernel
private theorem pair_5_53 : Fast.cell 36 21618 5 53 := by decide +kernel
private theorem pair_5_57 : Fast.cell 36 21618 5 57 := by decide +kernel
private theorem pair_5_58 : Fast.cell 36 21618 5 58 := by decide +kernel
private theorem pair_5_59 : Fast.cell 36 21618 5 59 := by decide +kernel
private theorem pair_5_61 : Fast.cell 36 21618 5 61 := by decide +kernel
private theorem pair_5_62 : Fast.cell 36 21618 5 62 := by decide +kernel
theorem band36_5 : (List.range (Nat.sqrt (21618/5)+1)).all (Fast.cell 36 21618 5) := by
  rw [show Nat.sqrt (21618/5) = 65 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65] : List ℕ).all (Fast.cell 36 21618 5) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_5_6, pair_5_7, by decide +kernel, by decide +kernel, by decide +kernel, pair_5_11, by decide +kernel, pair_5_13, pair_5_14, by decide +kernel, by decide +kernel, pair_5_17, by decide +kernel, pair_5_19, by decide +kernel, pair_5_21, pair_5_22, pair_5_23, by decide +kernel, by decide +kernel, pair_5_26, by decide +kernel, by decide +kernel, pair_5_29, by decide +kernel, pair_5_31, by decide +kernel, pair_5_33, pair_5_34, by decide +kernel, by decide +kernel, pair_5_37, pair_5_38, pair_5_39, by decide +kernel, pair_5_41, pair_5_42, pair_5_43, by decide +kernel, by decide +kernel, pair_5_46, pair_5_47, by decide +kernel, by decide +kernel, by decide +kernel, pair_5_51, by decide +kernel, pair_5_53, by decide +kernel, by decide +kernel, by decide +kernel, pair_5_57, pair_5_58, pair_5_59, by decide +kernel, pair_5_61, pair_5_62, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem pair_15_17 : Fast.cell 36 21618 15 17 := by decide +kernel
private theorem pair_15_19 : Fast.cell 36 21618 15 19 := by decide +kernel
private theorem part_15_22_0 : ((values 36 15 (2^36)).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_1 : (((values 36 15 (2^36)).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_2 : ((((values 36 15 (2^36)).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_3 : (((((values 36 15 (2^36)).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_4 : ((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_5 : (((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_6 : ((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_7 : (((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_8 : ((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_9 : (((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_10 : ((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_11 : (((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_12 : ((((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_13 : (((((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_14 : ((((((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem part_15_22_15 : ((((((((((((((((values 36 15 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 15 22 x y) := by decide +kernel
private theorem pair_15_22 : Fast.cell 36 21618 15 22 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=10) part_15_22_0 ?_
  refine stitch36 (n:=10) part_15_22_1 ?_
  refine stitch36 (n:=10) part_15_22_2 ?_
  refine stitch36 (n:=10) part_15_22_3 ?_
  refine stitch36 (n:=10) part_15_22_4 ?_
  refine stitch36 (n:=10) part_15_22_5 ?_
  refine stitch36 (n:=10) part_15_22_6 ?_
  refine stitch36 (n:=10) part_15_22_7 ?_
  refine stitch36 (n:=10) part_15_22_8 ?_
  refine stitch36 (n:=10) part_15_22_9 ?_
  refine stitch36 (n:=10) part_15_22_10 ?_
  refine stitch36 (n:=10) part_15_22_11 ?_
  refine stitch36 (n:=10) part_15_22_12 ?_
  refine stitch36 (n:=10) part_15_22_13 ?_
  refine stitch36 (n:=10) part_15_22_14 ?_
  exact part_15_22_15
private theorem pair_15_23 : Fast.cell 36 21618 15 23 := by decide +kernel
private theorem part_15_26_0 : ((values 36 15 (2^36)).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_1 : (((values 36 15 (2^36)).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_2 : ((((values 36 15 (2^36)).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_3 : (((((values 36 15 (2^36)).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_4 : ((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_5 : (((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_6 : ((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_7 : (((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_8 : ((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_9 : (((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_10 : ((((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_11 : (((((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_12 : ((((((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_13 : (((((((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem part_15_26_14 : (((((((((((((((values 36 15 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 15 26 x y) := by decide +kernel
private theorem pair_15_26 : Fast.cell 36 21618 15 26 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_15_26_0 ?_
  refine stitch36 (n:=11) part_15_26_1 ?_
  refine stitch36 (n:=11) part_15_26_2 ?_
  refine stitch36 (n:=11) part_15_26_3 ?_
  refine stitch36 (n:=11) part_15_26_4 ?_
  refine stitch36 (n:=11) part_15_26_5 ?_
  refine stitch36 (n:=11) part_15_26_6 ?_
  refine stitch36 (n:=11) part_15_26_7 ?_
  refine stitch36 (n:=11) part_15_26_8 ?_
  refine stitch36 (n:=11) part_15_26_9 ?_
  refine stitch36 (n:=11) part_15_26_10 ?_
  refine stitch36 (n:=11) part_15_26_11 ?_
  refine stitch36 (n:=11) part_15_26_12 ?_
  refine stitch36 (n:=11) part_15_26_13 ?_
  exact part_15_26_14
private theorem pair_15_29 : Fast.cell 36 21618 15 29 := by decide +kernel
private theorem pair_15_31 : Fast.cell 36 21618 15 31 := by decide +kernel
private theorem part_15_34_0 : ((values 36 15 (2^36)).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_1 : (((values 36 15 (2^36)).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_2 : ((((values 36 15 (2^36)).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_3 : (((((values 36 15 (2^36)).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_4 : ((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_5 : (((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_6 : ((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_7 : (((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_8 : ((((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_9 : (((((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_10 : ((((((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_11 : (((((((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem part_15_34_12 : (((((((((((((values 36 15 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 15 34 x y) := by decide +kernel
private theorem pair_15_34 : Fast.cell 36 21618 15 34 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_15_34_0 ?_
  refine stitch36 (n:=13) part_15_34_1 ?_
  refine stitch36 (n:=13) part_15_34_2 ?_
  refine stitch36 (n:=13) part_15_34_3 ?_
  refine stitch36 (n:=13) part_15_34_4 ?_
  refine stitch36 (n:=13) part_15_34_5 ?_
  refine stitch36 (n:=13) part_15_34_6 ?_
  refine stitch36 (n:=13) part_15_34_7 ?_
  refine stitch36 (n:=13) part_15_34_8 ?_
  refine stitch36 (n:=13) part_15_34_9 ?_
  refine stitch36 (n:=13) part_15_34_10 ?_
  refine stitch36 (n:=13) part_15_34_11 ?_
  exact part_15_34_12
private theorem pair_15_37 : Fast.cell 36 21618 15 37 := by decide +kernel
theorem band36_15 : (List.range (Nat.sqrt (21618/15)+1)).all (Fast.cell 36 21618 15) := by
  rw [show Nat.sqrt (21618/15) = 37 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37] : List ℕ).all (Fast.cell 36 21618 15) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_15_17, by decide +kernel, pair_15_19, by decide +kernel, by decide +kernel, pair_15_22, pair_15_23, by decide +kernel, by decide +kernel, pair_15_26, by decide +kernel, by decide +kernel, pair_15_29, by decide +kernel, pair_15_31, by decide +kernel, by decide +kernel, pair_15_34, by decide +kernel, by decide +kernel, pair_15_37, True.intro⟩
end ABC3
