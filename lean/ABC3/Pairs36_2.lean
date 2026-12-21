import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

private theorem pair_3_5 : Fast.cell 36 21618 3 5 := by decide +kernel
private theorem pair_3_7 : Fast.cell 36 21618 3 7 := by decide +kernel
private theorem part_3_10_0 : ((values 36 3 (2^36)).take 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 3 10 x y) := by decide +kernel
private theorem part_3_10_1 : (((values 36 3 (2^36)).drop 7).take 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 3 10 x y) := by decide +kernel
private theorem part_3_10_2 : ((((values 36 3 (2^36)).drop 7).drop 7).take 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 3 10 x y) := by decide +kernel
private theorem part_3_10_3 : ((((values 36 3 (2^36)).drop 7).drop 7).drop 7).all (fun x => (values 36 10 (2^36)).all fun y => Fast.pair 36 21618 3 10 x y) := by decide +kernel
private theorem pair_3_10 : Fast.cell 36 21618 3 10 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=7) part_3_10_0 ?_
  refine stitch36 (n:=7) part_3_10_1 ?_
  refine stitch36 (n:=7) part_3_10_2 ?_
  exact part_3_10_3
private theorem pair_3_11 : Fast.cell 36 21618 3 11 := by decide +kernel
private theorem pair_3_13 : Fast.cell 36 21618 3 13 := by decide +kernel
private theorem part_3_14_0 : ((values 36 3 (2^36)).take 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 3 14 x y) := by decide +kernel
private theorem part_3_14_1 : (((values 36 3 (2^36)).drop 8).take 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 3 14 x y) := by decide +kernel
private theorem part_3_14_2 : (((values 36 3 (2^36)).drop 8).drop 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 3 14 x y) := by decide +kernel
private theorem pair_3_14 : Fast.cell 36 21618 3 14 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=8) part_3_14_0 ?_
  refine stitch36 (n:=8) part_3_14_1 ?_
  exact part_3_14_2
private theorem pair_3_17 : Fast.cell 36 21618 3 17 := by decide +kernel
private theorem pair_3_19 : Fast.cell 36 21618 3 19 := by decide +kernel
private theorem part_3_22_0 : ((values 36 3 (2^36)).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 3 22 x y) := by decide +kernel
private theorem part_3_22_1 : (((values 36 3 (2^36)).drop 10).take 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 3 22 x y) := by decide +kernel
private theorem part_3_22_2 : (((values 36 3 (2^36)).drop 10).drop 10).all (fun x => (values 36 22 (2^36)).all fun y => Fast.pair 36 21618 3 22 x y) := by decide +kernel
private theorem pair_3_22 : Fast.cell 36 21618 3 22 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=10) part_3_22_0 ?_
  refine stitch36 (n:=10) part_3_22_1 ?_
  exact part_3_22_2
private theorem pair_3_23 : Fast.cell 36 21618 3 23 := by decide +kernel
private theorem part_3_26_0 : ((values 36 3 (2^36)).take 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 3 26 x y) := by decide +kernel
private theorem part_3_26_1 : ((values 36 3 (2^36)).drop 11).all (fun x => (values 36 26 (2^36)).all fun y => Fast.pair 36 21618 3 26 x y) := by decide +kernel
private theorem pair_3_26 : Fast.cell 36 21618 3 26 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_3_26_0 ?_
  exact part_3_26_1
private theorem pair_3_29 : Fast.cell 36 21618 3 29 := by decide +kernel
private theorem pair_3_31 : Fast.cell 36 21618 3 31 := by decide +kernel
private theorem part_3_34_0 : ((values 36 3 (2^36)).take 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 3 34 x y) := by decide +kernel
private theorem part_3_34_1 : ((values 36 3 (2^36)).drop 13).all (fun x => (values 36 34 (2^36)).all fun y => Fast.pair 36 21618 3 34 x y) := by decide +kernel
private theorem pair_3_34 : Fast.cell 36 21618 3 34 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_3_34_0 ?_
  exact part_3_34_1
private theorem pair_3_35 : Fast.cell 36 21618 3 35 := by decide +kernel
private theorem pair_3_37 : Fast.cell 36 21618 3 37 := by decide +kernel
private theorem part_3_38_0 : ((values 36 3 (2^36)).take 13).all (fun x => (values 36 38 (2^36)).all fun y => Fast.pair 36 21618 3 38 x y) := by decide +kernel
private theorem part_3_38_1 : ((values 36 3 (2^36)).drop 13).all (fun x => (values 36 38 (2^36)).all fun y => Fast.pair 36 21618 3 38 x y) := by decide +kernel
private theorem pair_3_38 : Fast.cell 36 21618 3 38 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_3_38_0 ?_
  exact part_3_38_1
private theorem pair_3_41 : Fast.cell 36 21618 3 41 := by decide +kernel
private theorem pair_3_43 : Fast.cell 36 21618 3 43 := by decide +kernel
private theorem part_3_46_0 : ((values 36 3 (2^36)).take 14).all (fun x => (values 36 46 (2^36)).all fun y => Fast.pair 36 21618 3 46 x y) := by decide +kernel
private theorem part_3_46_1 : ((values 36 3 (2^36)).drop 14).all (fun x => (values 36 46 (2^36)).all fun y => Fast.pair 36 21618 3 46 x y) := by decide +kernel
private theorem pair_3_46 : Fast.cell 36 21618 3 46 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=14) part_3_46_0 ?_
  exact part_3_46_1
private theorem pair_3_47 : Fast.cell 36 21618 3 47 := by decide +kernel
private theorem pair_3_53 : Fast.cell 36 21618 3 53 := by decide +kernel
private theorem pair_3_55 : Fast.cell 36 21618 3 55 := by decide +kernel
private theorem part_3_58_0 : ((values 36 3 (2^36)).take 16).all (fun x => (values 36 58 (2^36)).all fun y => Fast.pair 36 21618 3 58 x y) := by decide +kernel
private theorem part_3_58_1 : ((values 36 3 (2^36)).drop 16).all (fun x => (values 36 58 (2^36)).all fun y => Fast.pair 36 21618 3 58 x y) := by decide +kernel
private theorem pair_3_58 : Fast.cell 36 21618 3 58 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=16) part_3_58_0 ?_
  exact part_3_58_1
private theorem pair_3_59 : Fast.cell 36 21618 3 59 := by decide +kernel
private theorem pair_3_61 : Fast.cell 36 21618 3 61 := by decide +kernel
private theorem part_3_62_0 : ((values 36 3 (2^36)).take 16).all (fun x => (values 36 62 (2^36)).all fun y => Fast.pair 36 21618 3 62 x y) := by decide +kernel
private theorem part_3_62_1 : ((values 36 3 (2^36)).drop 16).all (fun x => (values 36 62 (2^36)).all fun y => Fast.pair 36 21618 3 62 x y) := by decide +kernel
private theorem pair_3_62 : Fast.cell 36 21618 3 62 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=16) part_3_62_0 ?_
  exact part_3_62_1
private theorem pair_3_65 : Fast.cell 36 21618 3 65 := by decide +kernel
private theorem pair_3_67 : Fast.cell 36 21618 3 67 := by decide +kernel
private theorem part_3_70_0 : ((values 36 3 (2^36)).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_1 : (((values 36 3 (2^36)).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_2 : ((((values 36 3 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_3 : (((((values 36 3 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_4 : ((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_5 : (((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_6 : ((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_7 : (((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_8 : ((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_9 : (((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_10 : ((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_11 : (((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_12 : ((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_13 : (((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_14 : ((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_15 : (((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_16 : ((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_17 : (((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_18 : ((((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_19 : (((((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_20 : ((((((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem part_3_70_21 : ((((((((((((((((((((((values 36 3 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 70 (2^36)).all fun y => Fast.pair 36 21618 3 70 x y) := by decide +kernel
private theorem pair_3_70 : Fast.cell 36 21618 3 70 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_3_70_0 ?_
  refine stitch36 (n:=1) part_3_70_1 ?_
  refine stitch36 (n:=1) part_3_70_2 ?_
  refine stitch36 (n:=1) part_3_70_3 ?_
  refine stitch36 (n:=1) part_3_70_4 ?_
  refine stitch36 (n:=1) part_3_70_5 ?_
  refine stitch36 (n:=1) part_3_70_6 ?_
  refine stitch36 (n:=1) part_3_70_7 ?_
  refine stitch36 (n:=1) part_3_70_8 ?_
  refine stitch36 (n:=1) part_3_70_9 ?_
  refine stitch36 (n:=1) part_3_70_10 ?_
  refine stitch36 (n:=1) part_3_70_11 ?_
  refine stitch36 (n:=1) part_3_70_12 ?_
  refine stitch36 (n:=1) part_3_70_13 ?_
  refine stitch36 (n:=1) part_3_70_14 ?_
  refine stitch36 (n:=1) part_3_70_15 ?_
  refine stitch36 (n:=1) part_3_70_16 ?_
  refine stitch36 (n:=1) part_3_70_17 ?_
  refine stitch36 (n:=1) part_3_70_18 ?_
  refine stitch36 (n:=1) part_3_70_19 ?_
  refine stitch36 (n:=1) part_3_70_20 ?_
  exact part_3_70_21
private theorem pair_3_71 : Fast.cell 36 21618 3 71 := by decide +kernel
private theorem pair_3_73 : Fast.cell 36 21618 3 73 := by decide +kernel
private theorem part_3_74_0 : ((values 36 3 (2^36)).take 17).all (fun x => (values 36 74 (2^36)).all fun y => Fast.pair 36 21618 3 74 x y) := by decide +kernel
private theorem part_3_74_1 : ((values 36 3 (2^36)).drop 17).all (fun x => (values 36 74 (2^36)).all fun y => Fast.pair 36 21618 3 74 x y) := by decide +kernel
private theorem pair_3_74 : Fast.cell 36 21618 3 74 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=17) part_3_74_0 ?_
  exact part_3_74_1
private theorem pair_3_77 : Fast.cell 36 21618 3 77 := by decide +kernel
private theorem pair_3_79 : Fast.cell 36 21618 3 79 := by decide +kernel
private theorem part_3_82_0 : ((values 36 3 (2^36)).take 18).all (fun x => (values 36 82 (2^36)).all fun y => Fast.pair 36 21618 3 82 x y) := by decide +kernel
private theorem part_3_82_1 : ((values 36 3 (2^36)).drop 18).all (fun x => (values 36 82 (2^36)).all fun y => Fast.pair 36 21618 3 82 x y) := by decide +kernel
private theorem pair_3_82 : Fast.cell 36 21618 3 82 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=18) part_3_82_0 ?_
  exact part_3_82_1
private theorem pair_3_83 : Fast.cell 36 21618 3 83 := by decide +kernel
theorem band36_3 : (List.range (Nat.sqrt (21618/3)+1)).all (Fast.cell 36 21618 3) := by
  rw [show Nat.sqrt (21618/3) = 84 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84] : List ℕ).all (Fast.cell 36 21618 3) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_3_5, by decide +kernel, pair_3_7, by decide +kernel, by decide +kernel, pair_3_10, pair_3_11, by decide +kernel, pair_3_13, pair_3_14, by decide +kernel, by decide +kernel, pair_3_17, by decide +kernel, pair_3_19, by decide +kernel, by decide +kernel, pair_3_22, pair_3_23, by decide +kernel, by decide +kernel, pair_3_26, by decide +kernel, by decide +kernel, pair_3_29, by decide +kernel, pair_3_31, by decide +kernel, by decide +kernel, pair_3_34, pair_3_35, by decide +kernel, pair_3_37, pair_3_38, by decide +kernel, by decide +kernel, pair_3_41, by decide +kernel, pair_3_43, by decide +kernel, by decide +kernel, pair_3_46, pair_3_47, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_3_53, by decide +kernel, pair_3_55, by decide +kernel, by decide +kernel, pair_3_58, pair_3_59, by decide +kernel, pair_3_61, pair_3_62, by decide +kernel, by decide +kernel, pair_3_65, by decide +kernel, pair_3_67, by decide +kernel, by decide +kernel, pair_3_70, pair_3_71, by decide +kernel, pair_3_73, pair_3_74, by decide +kernel, by decide +kernel, pair_3_77, by decide +kernel, pair_3_79, by decide +kernel, by decide +kernel, pair_3_82, pair_3_83, by decide +kernel, True.intro⟩
theorem band36_18 : (List.range (Nat.sqrt (21618/18)+1)).all (Fast.cell 36 21618 18) := by
  rw [show Nat.sqrt (21618/18) = 34 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] : List ℕ).all (Fast.cell 36 21618 18) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem pair_19_21 : Fast.cell 36 21618 19 21 := by decide +kernel
private theorem pair_19_22 : Fast.cell 36 21618 19 22 := by decide +kernel
private theorem pair_19_23 : Fast.cell 36 21618 19 23 := by decide +kernel
private theorem pair_19_26 : Fast.cell 36 21618 19 26 := by decide +kernel
private theorem pair_19_29 : Fast.cell 36 21618 19 29 := by decide +kernel
private theorem part_19_30_0 : ((values 36 19 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_1 : (((values 36 19 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_2 : ((((values 36 19 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_3 : (((((values 36 19 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_4 : ((((((values 36 19 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_5 : (((((((values 36 19 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_6 : ((((((((values 36 19 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem part_19_30_7 : ((((((((values 36 19 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 19 30 x y) := by decide +kernel
private theorem pair_19_30 : Fast.cell 36 21618 19 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_19_30_0 ?_
  refine stitch36 (n:=1) part_19_30_1 ?_
  refine stitch36 (n:=1) part_19_30_2 ?_
  refine stitch36 (n:=1) part_19_30_3 ?_
  refine stitch36 (n:=1) part_19_30_4 ?_
  refine stitch36 (n:=1) part_19_30_5 ?_
  refine stitch36 (n:=1) part_19_30_6 ?_
  exact part_19_30_7
private theorem pair_19_31 : Fast.cell 36 21618 19 31 := by decide +kernel
private theorem pair_19_33 : Fast.cell 36 21618 19 33 := by decide +kernel
theorem band36_19 : (List.range (Nat.sqrt (21618/19)+1)).all (Fast.cell 36 21618 19) := by
  rw [show Nat.sqrt (21618/19) = 33 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : List ℕ).all (Fast.cell 36 21618 19) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_19_21, pair_19_22, pair_19_23, by decide +kernel, by decide +kernel, pair_19_26, by decide +kernel, by decide +kernel, pair_19_29, pair_19_30, pair_19_31, by decide +kernel, pair_19_33, True.intro⟩
theorem band36_24 : (List.range (Nat.sqrt (21618/24)+1)).all (Fast.cell 36 21618 24) := by
  rw [show Nat.sqrt (21618/24) = 30 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ).all (Fast.cell 36 21618 24) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
theorem band36_25 : (List.range (Nat.sqrt (21618/25)+1)).all (Fast.cell 36 21618 25) := by
  rw [show Nat.sqrt (21618/25) = 29 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).all (Fast.cell 36 21618 25) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
theorem band36_26 : (List.range (Nat.sqrt (21618/26)+1)).all (Fast.cell 36 21618 26) := by
  rw [show Nat.sqrt (21618/26) = 28 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] : List ℕ).all (Fast.cell 36 21618 26) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
theorem band36_27 : (List.range (Nat.sqrt (21618/27)+1)).all (Fast.cell 36 21618 27) := by
  rw [show Nat.sqrt (21618/27) = 28 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] : List ℕ).all (Fast.cell 36 21618 27) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
end ABC3
