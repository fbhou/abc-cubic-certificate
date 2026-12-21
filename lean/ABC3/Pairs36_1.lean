import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

private theorem pair_2_3 : Fast.cell 36 21618 2 3 := by decide +kernel
private theorem pair_2_5 : Fast.cell 36 21618 2 5 := by decide +kernel
private theorem pair_2_7 : Fast.cell 36 21618 2 7 := by decide +kernel
private theorem pair_2_11 : Fast.cell 36 21618 2 11 := by decide +kernel
private theorem pair_2_13 : Fast.cell 36 21618 2 13 := by decide +kernel
private theorem part_2_15_0 : ((values 36 2 (2^36)).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 2 15 x y) := by decide +kernel
private theorem part_2_15_1 : (((values 36 2 (2^36)).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 2 15 x y) := by decide +kernel
private theorem part_2_15_2 : ((((values 36 2 (2^36)).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 2 15 x y) := by decide +kernel
private theorem part_2_15_3 : ((((values 36 2 (2^36)).drop 11).drop 11).drop 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 2 15 x y) := by decide +kernel
private theorem pair_2_15 : Fast.cell 36 21618 2 15 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_2_15_0 ?_
  refine stitch36 (n:=11) part_2_15_1 ?_
  refine stitch36 (n:=11) part_2_15_2 ?_
  exact part_2_15_3
private theorem pair_2_17 : Fast.cell 36 21618 2 17 := by decide +kernel
private theorem pair_2_19 : Fast.cell 36 21618 2 19 := by decide +kernel
private theorem part_2_21_0 : ((values 36 2 (2^36)).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 2 21 x y) := by decide +kernel
private theorem part_2_21_1 : (((values 36 2 (2^36)).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 2 21 x y) := by decide +kernel
private theorem part_2_21_2 : (((values 36 2 (2^36)).drop 13).drop 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 2 21 x y) := by decide +kernel
private theorem pair_2_21 : Fast.cell 36 21618 2 21 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_2_21_0 ?_
  refine stitch36 (n:=13) part_2_21_1 ?_
  exact part_2_21_2
private theorem pair_2_23 : Fast.cell 36 21618 2 23 := by decide +kernel
private theorem pair_2_29 : Fast.cell 36 21618 2 29 := by decide +kernel
private theorem pair_2_31 : Fast.cell 36 21618 2 31 := by decide +kernel
private theorem part_2_33_0 : ((values 36 2 (2^36)).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 2 33 x y) := by decide +kernel
private theorem part_2_33_1 : (((values 36 2 (2^36)).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 2 33 x y) := by decide +kernel
private theorem part_2_33_2 : (((values 36 2 (2^36)).drop 17).drop 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 2 33 x y) := by decide +kernel
private theorem pair_2_33 : Fast.cell 36 21618 2 33 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=17) part_2_33_0 ?_
  refine stitch36 (n:=17) part_2_33_1 ?_
  exact part_2_33_2
private theorem part_2_35_0 : ((values 36 2 (2^36)).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 2 35 x y) := by decide +kernel
private theorem part_2_35_1 : ((values 36 2 (2^36)).drop 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 2 35 x y) := by decide +kernel
private theorem pair_2_35 : Fast.cell 36 21618 2 35 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=20) part_2_35_0 ?_
  exact part_2_35_1
private theorem pair_2_37 : Fast.cell 36 21618 2 37 := by decide +kernel
private theorem part_2_39_0 : ((values 36 2 (2^36)).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 2 39 x y) := by decide +kernel
private theorem part_2_39_1 : ((values 36 2 (2^36)).drop 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 2 39 x y) := by decide +kernel
private theorem pair_2_39 : Fast.cell 36 21618 2 39 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=18) part_2_39_0 ?_
  exact part_2_39_1
private theorem pair_2_41 : Fast.cell 36 21618 2 41 := by decide +kernel
private theorem pair_2_43 : Fast.cell 36 21618 2 43 := by decide +kernel
private theorem pair_2_47 : Fast.cell 36 21618 2 47 := by decide +kernel
private theorem part_2_51_0 : ((values 36 2 (2^36)).take 21).all (fun x => (values 36 51 (2^36)).all fun y => Fast.pair 36 21618 2 51 x y) := by decide +kernel
private theorem part_2_51_1 : ((values 36 2 (2^36)).drop 21).all (fun x => (values 36 51 (2^36)).all fun y => Fast.pair 36 21618 2 51 x y) := by decide +kernel
private theorem pair_2_51 : Fast.cell 36 21618 2 51 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=21) part_2_51_0 ?_
  exact part_2_51_1
private theorem pair_2_53 : Fast.cell 36 21618 2 53 := by decide +kernel
private theorem part_2_55_0 : ((values 36 2 (2^36)).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 2 55 x y) := by decide +kernel
private theorem part_2_55_1 : ((values 36 2 (2^36)).drop 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 2 55 x y) := by decide +kernel
private theorem pair_2_55 : Fast.cell 36 21618 2 55 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=25) part_2_55_0 ?_
  exact part_2_55_1
private theorem part_2_57_0 : ((values 36 2 (2^36)).take 22).all (fun x => (values 36 57 (2^36)).all fun y => Fast.pair 36 21618 2 57 x y) := by decide +kernel
private theorem part_2_57_1 : ((values 36 2 (2^36)).drop 22).all (fun x => (values 36 57 (2^36)).all fun y => Fast.pair 36 21618 2 57 x y) := by decide +kernel
private theorem pair_2_57 : Fast.cell 36 21618 2 57 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=22) part_2_57_0 ?_
  exact part_2_57_1
private theorem pair_2_59 : Fast.cell 36 21618 2 59 := by decide +kernel
private theorem pair_2_61 : Fast.cell 36 21618 2 61 := by decide +kernel
private theorem part_2_65_0 : ((values 36 2 (2^36)).take 28).all (fun x => (values 36 65 (2^36)).all fun y => Fast.pair 36 21618 2 65 x y) := by decide +kernel
private theorem part_2_65_1 : ((values 36 2 (2^36)).drop 28).all (fun x => (values 36 65 (2^36)).all fun y => Fast.pair 36 21618 2 65 x y) := by decide +kernel
private theorem pair_2_65 : Fast.cell 36 21618 2 65 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=28) part_2_65_0 ?_
  exact part_2_65_1
private theorem pair_2_67 : Fast.cell 36 21618 2 67 := by decide +kernel
private theorem part_2_69_0 : ((values 36 2 (2^36)).take 23).all (fun x => (values 36 69 (2^36)).all fun y => Fast.pair 36 21618 2 69 x y) := by decide +kernel
private theorem part_2_69_1 : ((values 36 2 (2^36)).drop 23).all (fun x => (values 36 69 (2^36)).all fun y => Fast.pair 36 21618 2 69 x y) := by decide +kernel
private theorem pair_2_69 : Fast.cell 36 21618 2 69 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=23) part_2_69_0 ?_
  exact part_2_69_1
private theorem pair_2_71 : Fast.cell 36 21618 2 71 := by decide +kernel
private theorem pair_2_73 : Fast.cell 36 21618 2 73 := by decide +kernel
private theorem pair_2_77 : Fast.cell 36 21618 2 77 := by decide +kernel
private theorem pair_2_79 : Fast.cell 36 21618 2 79 := by decide +kernel
private theorem pair_2_83 : Fast.cell 36 21618 2 83 := by decide +kernel
private theorem pair_2_85 : Fast.cell 36 21618 2 85 := by decide +kernel
private theorem part_2_87_0 : ((values 36 2 (2^36)).take 25).all (fun x => (values 36 87 (2^36)).all fun y => Fast.pair 36 21618 2 87 x y) := by decide +kernel
private theorem part_2_87_1 : ((values 36 2 (2^36)).drop 25).all (fun x => (values 36 87 (2^36)).all fun y => Fast.pair 36 21618 2 87 x y) := by decide +kernel
private theorem pair_2_87 : Fast.cell 36 21618 2 87 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=25) part_2_87_0 ?_
  exact part_2_87_1
private theorem pair_2_89 : Fast.cell 36 21618 2 89 := by decide +kernel
private theorem pair_2_91 : Fast.cell 36 21618 2 91 := by decide +kernel
private theorem part_2_93_0 : ((values 36 2 (2^36)).take 26).all (fun x => (values 36 93 (2^36)).all fun y => Fast.pair 36 21618 2 93 x y) := by decide +kernel
private theorem part_2_93_1 : ((values 36 2 (2^36)).drop 26).all (fun x => (values 36 93 (2^36)).all fun y => Fast.pair 36 21618 2 93 x y) := by decide +kernel
private theorem pair_2_93 : Fast.cell 36 21618 2 93 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=26) part_2_93_0 ?_
  exact part_2_93_1
private theorem pair_2_95 : Fast.cell 36 21618 2 95 := by decide +kernel
private theorem pair_2_97 : Fast.cell 36 21618 2 97 := by decide +kernel
private theorem pair_2_101 : Fast.cell 36 21618 2 101 := by decide +kernel
private theorem pair_2_103 : Fast.cell 36 21618 2 103 := by decide +kernel
theorem band36_2 : (List.range (Nat.sqrt (21618/2)+1)).all (Fast.cell 36 21618 2) := by
  rw [show Nat.sqrt (21618/2) = 103 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103] : List ℕ).all (Fast.cell 36 21618 2) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, pair_2_3, by decide +kernel, pair_2_5, by decide +kernel, pair_2_7, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_11, by decide +kernel, pair_2_13, by decide +kernel, pair_2_15, by decide +kernel, pair_2_17, by decide +kernel, pair_2_19, by decide +kernel, pair_2_21, by decide +kernel, pair_2_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_29, by decide +kernel, pair_2_31, by decide +kernel, pair_2_33, by decide +kernel, pair_2_35, by decide +kernel, pair_2_37, by decide +kernel, pair_2_39, by decide +kernel, pair_2_41, by decide +kernel, pair_2_43, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_47, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_51, by decide +kernel, pair_2_53, by decide +kernel, pair_2_55, by decide +kernel, pair_2_57, by decide +kernel, pair_2_59, by decide +kernel, pair_2_61, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_65, by decide +kernel, pair_2_67, by decide +kernel, pair_2_69, by decide +kernel, pair_2_71, by decide +kernel, pair_2_73, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_77, by decide +kernel, pair_2_79, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_83, by decide +kernel, pair_2_85, by decide +kernel, pair_2_87, by decide +kernel, pair_2_89, by decide +kernel, pair_2_91, by decide +kernel, pair_2_93, by decide +kernel, pair_2_95, by decide +kernel, pair_2_97, by decide +kernel, by decide +kernel, by decide +kernel, pair_2_101, by decide +kernel, pair_2_103, True.intro⟩
private theorem part_14_15_0 : ((values 36 14 (2^36)).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_1 : (((values 36 14 (2^36)).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_2 : ((((values 36 14 (2^36)).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_3 : (((((values 36 14 (2^36)).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_4 : ((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_5 : (((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_6 : ((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_7 : (((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_8 : ((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_9 : (((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_10 : ((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_11 : (((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_12 : ((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_13 : (((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_14 : ((((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_15 : (((((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_16 : ((((((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_17 : (((((((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).take 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem part_14_15_18 : (((((((((((((((((((values 36 14 (2^36)).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).drop 11).all (fun x => (values 36 15 (2^36)).all fun y => Fast.pair 36 21618 14 15 x y) := by decide +kernel
private theorem pair_14_15 : Fast.cell 36 21618 14 15 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=11) part_14_15_0 ?_
  refine stitch36 (n:=11) part_14_15_1 ?_
  refine stitch36 (n:=11) part_14_15_2 ?_
  refine stitch36 (n:=11) part_14_15_3 ?_
  refine stitch36 (n:=11) part_14_15_4 ?_
  refine stitch36 (n:=11) part_14_15_5 ?_
  refine stitch36 (n:=11) part_14_15_6 ?_
  refine stitch36 (n:=11) part_14_15_7 ?_
  refine stitch36 (n:=11) part_14_15_8 ?_
  refine stitch36 (n:=11) part_14_15_9 ?_
  refine stitch36 (n:=11) part_14_15_10 ?_
  refine stitch36 (n:=11) part_14_15_11 ?_
  refine stitch36 (n:=11) part_14_15_12 ?_
  refine stitch36 (n:=11) part_14_15_13 ?_
  refine stitch36 (n:=11) part_14_15_14 ?_
  refine stitch36 (n:=11) part_14_15_15 ?_
  refine stitch36 (n:=11) part_14_15_16 ?_
  refine stitch36 (n:=11) part_14_15_17 ?_
  exact part_14_15_18
private theorem pair_14_17 : Fast.cell 36 21618 14 17 := by decide +kernel
private theorem pair_14_19 : Fast.cell 36 21618 14 19 := by decide +kernel
private theorem pair_14_23 : Fast.cell 36 21618 14 23 := by decide +kernel
private theorem pair_14_29 : Fast.cell 36 21618 14 29 := by decide +kernel
private theorem pair_14_31 : Fast.cell 36 21618 14 31 := by decide +kernel
private theorem part_14_33_0 : ((values 36 14 (2^36)).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_1 : (((values 36 14 (2^36)).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_2 : ((((values 36 14 (2^36)).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_3 : (((((values 36 14 (2^36)).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_4 : ((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_5 : (((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_6 : ((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_7 : (((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_8 : ((((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_9 : (((((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_10 : ((((((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_11 : (((((((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem part_14_33_12 : (((((((((((((values 36 14 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 14 33 x y) := by decide +kernel
private theorem pair_14_33 : Fast.cell 36 21618 14 33 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=17) part_14_33_0 ?_
  refine stitch36 (n:=17) part_14_33_1 ?_
  refine stitch36 (n:=17) part_14_33_2 ?_
  refine stitch36 (n:=17) part_14_33_3 ?_
  refine stitch36 (n:=17) part_14_33_4 ?_
  refine stitch36 (n:=17) part_14_33_5 ?_
  refine stitch36 (n:=17) part_14_33_6 ?_
  refine stitch36 (n:=17) part_14_33_7 ?_
  refine stitch36 (n:=17) part_14_33_8 ?_
  refine stitch36 (n:=17) part_14_33_9 ?_
  refine stitch36 (n:=17) part_14_33_10 ?_
  refine stitch36 (n:=17) part_14_33_11 ?_
  exact part_14_33_12
private theorem pair_14_37 : Fast.cell 36 21618 14 37 := by decide +kernel
private theorem part_14_39_0 : ((values 36 14 (2^36)).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_1 : (((values 36 14 (2^36)).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_2 : ((((values 36 14 (2^36)).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_3 : (((((values 36 14 (2^36)).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_4 : ((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_5 : (((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_6 : ((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_7 : (((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_8 : ((((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_9 : (((((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_10 : ((((((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem part_14_39_11 : ((((((((((((values 36 14 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 14 39 x y) := by decide +kernel
private theorem pair_14_39 : Fast.cell 36 21618 14 39 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=18) part_14_39_0 ?_
  refine stitch36 (n:=18) part_14_39_1 ?_
  refine stitch36 (n:=18) part_14_39_2 ?_
  refine stitch36 (n:=18) part_14_39_3 ?_
  refine stitch36 (n:=18) part_14_39_4 ?_
  refine stitch36 (n:=18) part_14_39_5 ?_
  refine stitch36 (n:=18) part_14_39_6 ?_
  refine stitch36 (n:=18) part_14_39_7 ?_
  refine stitch36 (n:=18) part_14_39_8 ?_
  refine stitch36 (n:=18) part_14_39_9 ?_
  refine stitch36 (n:=18) part_14_39_10 ?_
  exact part_14_39_11
theorem band36_14 : (List.range (Nat.sqrt (21618/14)+1)).all (Fast.cell 36 21618 14) := by
  rw [show Nat.sqrt (21618/14) = 39 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] : List ℕ).all (Fast.cell 36 21618 14) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_14_15, by decide +kernel, pair_14_17, by decide +kernel, pair_14_19, by decide +kernel, by decide +kernel, by decide +kernel, pair_14_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_14_29, by decide +kernel, pair_14_31, by decide +kernel, pair_14_33, by decide +kernel, by decide +kernel, by decide +kernel, pair_14_37, by decide +kernel, pair_14_39, True.intro⟩
end ABC3
