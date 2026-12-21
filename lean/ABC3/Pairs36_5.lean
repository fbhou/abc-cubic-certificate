import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

private theorem part_7_10_0 : ((values 36 7 (2^36)).take 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 7 10 x y) := by decide +kernel
private theorem part_7_10_1 : ((values 36 7 (2^36)).drop 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 7 10 x y) := by decide +kernel
private theorem pair_7_10 : Fast.cell 36 21618 7 10 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=7) part_7_10_0 ?_
  exact part_7_10_1
private theorem pair_7_11 : Fast.cell 36 21618 7 11 := by decide +kernel
private theorem pair_7_13 : Fast.cell 36 21618 7 13 := by decide +kernel
private theorem pair_7_15 : Fast.cell 36 21618 7 15 := by decide +kernel
private theorem pair_7_17 : Fast.cell 36 21618 7 17 := by decide +kernel
private theorem pair_7_19 : Fast.cell 36 21618 7 19 := by decide +kernel
private theorem pair_7_22 : Fast.cell 36 21618 7 22 := by decide +kernel
private theorem pair_7_23 : Fast.cell 36 21618 7 23 := by decide +kernel
private theorem pair_7_26 : Fast.cell 36 21618 7 26 := by decide +kernel
private theorem pair_7_29 : Fast.cell 36 21618 7 29 := by decide +kernel
private theorem part_7_30_0 : ((values 36 7 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_1 : (((values 36 7 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_2 : ((((values 36 7 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_3 : (((((values 36 7 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_4 : ((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_5 : (((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_6 : ((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_7 : (((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_8 : ((((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_9 : (((((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_10 : ((((((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem part_7_30_11 : ((((((((((((values 36 7 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 7 30 x y) := by decide +kernel
private theorem pair_7_30 : Fast.cell 36 21618 7 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_7_30_0 ?_
  refine stitch36 (n:=1) part_7_30_1 ?_
  refine stitch36 (n:=1) part_7_30_2 ?_
  refine stitch36 (n:=1) part_7_30_3 ?_
  refine stitch36 (n:=1) part_7_30_4 ?_
  refine stitch36 (n:=1) part_7_30_5 ?_
  refine stitch36 (n:=1) part_7_30_6 ?_
  refine stitch36 (n:=1) part_7_30_7 ?_
  refine stitch36 (n:=1) part_7_30_8 ?_
  refine stitch36 (n:=1) part_7_30_9 ?_
  refine stitch36 (n:=1) part_7_30_10 ?_
  exact part_7_30_11
private theorem pair_7_31 : Fast.cell 36 21618 7 31 := by decide +kernel
private theorem pair_7_33 : Fast.cell 36 21618 7 33 := by decide +kernel
private theorem pair_7_34 : Fast.cell 36 21618 7 34 := by decide +kernel
private theorem pair_7_37 : Fast.cell 36 21618 7 37 := by decide +kernel
private theorem pair_7_38 : Fast.cell 36 21618 7 38 := by decide +kernel
private theorem pair_7_39 : Fast.cell 36 21618 7 39 := by decide +kernel
private theorem pair_7_41 : Fast.cell 36 21618 7 41 := by decide +kernel
private theorem pair_7_43 : Fast.cell 36 21618 7 43 := by decide +kernel
private theorem pair_7_46 : Fast.cell 36 21618 7 46 := by decide +kernel
private theorem pair_7_47 : Fast.cell 36 21618 7 47 := by decide +kernel
private theorem pair_7_51 : Fast.cell 36 21618 7 51 := by decide +kernel
private theorem pair_7_53 : Fast.cell 36 21618 7 53 := by decide +kernel
private theorem pair_7_55 : Fast.cell 36 21618 7 55 := by decide +kernel
theorem band36_7 : (List.range (Nat.sqrt (21618/7)+1)).all (Fast.cell 36 21618 7) := by
  rw [show Nat.sqrt (21618/7) = 55 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55] : List ℕ).all (Fast.cell 36 21618 7) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_7_10, pair_7_11, by decide +kernel, pair_7_13, by decide +kernel, pair_7_15, by decide +kernel, pair_7_17, by decide +kernel, pair_7_19, by decide +kernel, by decide +kernel, pair_7_22, pair_7_23, by decide +kernel, by decide +kernel, pair_7_26, by decide +kernel, by decide +kernel, pair_7_29, pair_7_30, pair_7_31, by decide +kernel, pair_7_33, pair_7_34, by decide +kernel, by decide +kernel, pair_7_37, pair_7_38, pair_7_39, by decide +kernel, pair_7_41, by decide +kernel, pair_7_43, by decide +kernel, by decide +kernel, pair_7_46, pair_7_47, by decide +kernel, by decide +kernel, by decide +kernel, pair_7_51, by decide +kernel, pair_7_53, by decide +kernel, pair_7_55, True.intro⟩
theorem band36_12 : (List.range (Nat.sqrt (21618/12)+1)).all (Fast.cell 36 21618 12) := by
  rw [show Nat.sqrt (21618/12) = 42 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42] : List ℕ).all (Fast.cell 36 21618 12) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem pair_13_14 : Fast.cell 36 21618 13 14 := by decide +kernel
private theorem pair_13_15 : Fast.cell 36 21618 13 15 := by decide +kernel
private theorem pair_13_17 : Fast.cell 36 21618 13 17 := by decide +kernel
private theorem pair_13_19 : Fast.cell 36 21618 13 19 := by decide +kernel
private theorem pair_13_21 : Fast.cell 36 21618 13 21 := by decide +kernel
private theorem pair_13_22 : Fast.cell 36 21618 13 22 := by decide +kernel
private theorem pair_13_23 : Fast.cell 36 21618 13 23 := by decide +kernel
private theorem pair_13_29 : Fast.cell 36 21618 13 29 := by decide +kernel
private theorem part_13_30_0 : ((values 36 13 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_1 : (((values 36 13 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_2 : ((((values 36 13 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_3 : (((((values 36 13 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_4 : ((((((values 36 13 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_5 : (((((((values 36 13 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_6 : ((((((((values 36 13 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_7 : (((((((((values 36 13 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem part_13_30_8 : (((((((((values 36 13 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 13 30 x y) := by decide +kernel
private theorem pair_13_30 : Fast.cell 36 21618 13 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_13_30_0 ?_
  refine stitch36 (n:=1) part_13_30_1 ?_
  refine stitch36 (n:=1) part_13_30_2 ?_
  refine stitch36 (n:=1) part_13_30_3 ?_
  refine stitch36 (n:=1) part_13_30_4 ?_
  refine stitch36 (n:=1) part_13_30_5 ?_
  refine stitch36 (n:=1) part_13_30_6 ?_
  refine stitch36 (n:=1) part_13_30_7 ?_
  exact part_13_30_8
private theorem pair_13_31 : Fast.cell 36 21618 13 31 := by decide +kernel
private theorem pair_13_33 : Fast.cell 36 21618 13 33 := by decide +kernel
private theorem pair_13_34 : Fast.cell 36 21618 13 34 := by decide +kernel
private theorem pair_13_35 : Fast.cell 36 21618 13 35 := by decide +kernel
private theorem pair_13_37 : Fast.cell 36 21618 13 37 := by decide +kernel
private theorem pair_13_38 : Fast.cell 36 21618 13 38 := by decide +kernel
theorem band36_13 : (List.range (Nat.sqrt (21618/13)+1)).all (Fast.cell 36 21618 13) := by
  rw [show Nat.sqrt (21618/13) = 40 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40] : List ℕ).all (Fast.cell 36 21618 13) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_13_14, pair_13_15, by decide +kernel, pair_13_17, by decide +kernel, pair_13_19, by decide +kernel, pair_13_21, pair_13_22, pair_13_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_13_29, pair_13_30, pair_13_31, by decide +kernel, pair_13_33, pair_13_34, pair_13_35, by decide +kernel, pair_13_37, pair_13_38, by decide +kernel, by decide +kernel, True.intro⟩
theorem band36_20 : (List.range (Nat.sqrt (21618/20)+1)).all (Fast.cell 36 21618 20) := by
  rw [show Nat.sqrt (21618/20) = 32 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32] : List ℕ).all (Fast.cell 36 21618 20) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem part_21_22_0 : ((values 36 21 (2^36)).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_1 : (((values 36 21 (2^36)).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_2 : ((((values 36 21 (2^36)).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_3 : (((((values 36 21 (2^36)).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_4 : ((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_5 : (((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_6 : ((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_7 : (((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_8 : ((((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_9 : (((((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_10 : ((((((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_11 : (((((((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem part_21_22_12 : (((((((((((((values 36 21 (2^36)).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).drop 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 21 22 x y) := by decide +kernel
private theorem pair_21_22 : Fast.cell 36 21618 21 22 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=10) part_21_22_0 ?_
  refine stitch36 (n:=10) part_21_22_1 ?_
  refine stitch36 (n:=10) part_21_22_2 ?_
  refine stitch36 (n:=10) part_21_22_3 ?_
  refine stitch36 (n:=10) part_21_22_4 ?_
  refine stitch36 (n:=10) part_21_22_5 ?_
  refine stitch36 (n:=10) part_21_22_6 ?_
  refine stitch36 (n:=10) part_21_22_7 ?_
  refine stitch36 (n:=10) part_21_22_8 ?_
  refine stitch36 (n:=10) part_21_22_9 ?_
  refine stitch36 (n:=10) part_21_22_10 ?_
  refine stitch36 (n:=10) part_21_22_11 ?_
  exact part_21_22_12
private theorem pair_21_23 : Fast.cell 36 21618 21 23 := by decide +kernel
private theorem part_21_26_0 : ((values 36 21 (2^36)).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_1 : (((values 36 21 (2^36)).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_2 : ((((values 36 21 (2^36)).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_3 : (((((values 36 21 (2^36)).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_4 : ((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_5 : (((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_6 : ((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_7 : (((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_8 : ((((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_9 : (((((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_10 : ((((((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem part_21_26_11 : ((((((((((((values 36 21 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 21 26 x y) := by decide +kernel
private theorem pair_21_26 : Fast.cell 36 21618 21 26 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_21_26_0 ?_
  refine stitch36 (n:=11) part_21_26_1 ?_
  refine stitch36 (n:=11) part_21_26_2 ?_
  refine stitch36 (n:=11) part_21_26_3 ?_
  refine stitch36 (n:=11) part_21_26_4 ?_
  refine stitch36 (n:=11) part_21_26_5 ?_
  refine stitch36 (n:=11) part_21_26_6 ?_
  refine stitch36 (n:=11) part_21_26_7 ?_
  refine stitch36 (n:=11) part_21_26_8 ?_
  refine stitch36 (n:=11) part_21_26_9 ?_
  refine stitch36 (n:=11) part_21_26_10 ?_
  exact part_21_26_11
private theorem pair_21_29 : Fast.cell 36 21618 21 29 := by decide +kernel
private theorem pair_21_31 : Fast.cell 36 21618 21 31 := by decide +kernel
theorem band36_21 : (List.range (Nat.sqrt (21618/21)+1)).all (Fast.cell 36 21618 21) := by
  rw [show Nat.sqrt (21618/21) = 32 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32] : List ℕ).all (Fast.cell 36 21618 21) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_21_22, pair_21_23, by decide +kernel, by decide +kernel, pair_21_26, by decide +kernel, by decide +kernel, pair_21_29, by decide +kernel, pair_21_31, by decide +kernel, True.intro⟩
end ABC3
