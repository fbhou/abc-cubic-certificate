import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

theorem band36_8 : (List.range (Nat.sqrt (21618/8)+1)).all (Fast.cell 36 21618 8) := by
  rw [show Nat.sqrt (21618/8) = 51 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] : List ℕ).all (Fast.cell 36 21618 8) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
theorem band36_9 : (List.range (Nat.sqrt (21618/9)+1)).all (Fast.cell 36 21618 9) := by
  rw [show Nat.sqrt (21618/9) = 49 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49] : List ℕ).all (Fast.cell 36 21618 9) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem part_10_11_0 : ((values 36 10 (2^36)).take 180).all (fun x => (values 36 11 (2^36)).all fun y => Fast.pair 36 21618 10 11 x y) := by decide +kernel
private theorem part_10_11_1 : ((values 36 10 (2^36)).drop 180).all (fun x => (values 36 11 (2^36)).all fun y => Fast.pair 36 21618 10 11 x y) := by decide +kernel
private theorem pair_10_11 : Fast.cell 36 21618 10 11 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=180) part_10_11_0 ?_
  exact part_10_11_1
private theorem part_10_13_0 : ((values 36 10 (2^36)).take 200).all (fun x => (values 36 13 (2^36)).all fun y => Fast.pair 36 21618 10 13 x y) := by decide +kernel
private theorem part_10_13_1 : ((values 36 10 (2^36)).drop 200).all (fun x => (values 36 13 (2^36)).all fun y => Fast.pair 36 21618 10 13 x y) := by decide +kernel
private theorem pair_10_13 : Fast.cell 36 21618 10 13 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=200) part_10_13_0 ?_
  exact part_10_13_1
private theorem part_10_17_0 : ((values 36 10 (2^36)).take 225).all (fun x => (values 36 17 (2^36)).all fun y => Fast.pair 36 21618 10 17 x y) := by decide +kernel
private theorem part_10_17_1 : ((values 36 10 (2^36)).drop 225).all (fun x => (values 36 17 (2^36)).all fun y => Fast.pair 36 21618 10 17 x y) := by decide +kernel
private theorem pair_10_17 : Fast.cell 36 21618 10 17 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=225) part_10_17_0 ?_
  exact part_10_17_1
private theorem part_10_19_0 : ((values 36 10 (2^36)).take 225).all (fun x => (values 36 19 (2^36)).all fun y => Fast.pair 36 21618 10 19 x y) := by decide +kernel
private theorem part_10_19_1 : ((values 36 10 (2^36)).drop 225).all (fun x => (values 36 19 (2^36)).all fun y => Fast.pair 36 21618 10 19 x y) := by decide +kernel
private theorem pair_10_19 : Fast.cell 36 21618 10 19 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=225) part_10_19_0 ?_
  exact part_10_19_1
private theorem part_10_21_0 : ((values 36 10 (2^36)).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_1 : (((values 36 10 (2^36)).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_2 : ((((values 36 10 (2^36)).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_3 : (((((values 36 10 (2^36)).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_4 : ((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_5 : (((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_6 : ((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_7 : (((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_8 : ((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_9 : (((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_10 : ((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_11 : (((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_12 : ((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_13 : (((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_14 : ((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_15 : (((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_16 : ((((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_17 : (((((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_18 : ((((((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).take 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem part_10_21_19 : ((((((((((((((((((((values 36 10 (2^36)).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).drop 13).all (fun x => (values 36 21 (2^36)).all fun y => Fast.pair 36 21618 10 21 x y) := by decide +kernel
private theorem pair_10_21 : Fast.cell 36 21618 10 21 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=13) part_10_21_0 ?_
  refine stitch36 (n:=13) part_10_21_1 ?_
  refine stitch36 (n:=13) part_10_21_2 ?_
  refine stitch36 (n:=13) part_10_21_3 ?_
  refine stitch36 (n:=13) part_10_21_4 ?_
  refine stitch36 (n:=13) part_10_21_5 ?_
  refine stitch36 (n:=13) part_10_21_6 ?_
  refine stitch36 (n:=13) part_10_21_7 ?_
  refine stitch36 (n:=13) part_10_21_8 ?_
  refine stitch36 (n:=13) part_10_21_9 ?_
  refine stitch36 (n:=13) part_10_21_10 ?_
  refine stitch36 (n:=13) part_10_21_11 ?_
  refine stitch36 (n:=13) part_10_21_12 ?_
  refine stitch36 (n:=13) part_10_21_13 ?_
  refine stitch36 (n:=13) part_10_21_14 ?_
  refine stitch36 (n:=13) part_10_21_15 ?_
  refine stitch36 (n:=13) part_10_21_16 ?_
  refine stitch36 (n:=13) part_10_21_17 ?_
  refine stitch36 (n:=13) part_10_21_18 ?_
  exact part_10_21_19
private theorem pair_10_23 : Fast.cell 36 21618 10 23 := by decide +kernel
private theorem pair_10_29 : Fast.cell 36 21618 10 29 := by decide +kernel
private theorem pair_10_31 : Fast.cell 36 21618 10 31 := by decide +kernel
private theorem part_10_33_0 : ((values 36 10 (2^36)).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_1 : (((values 36 10 (2^36)).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_2 : ((((values 36 10 (2^36)).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_3 : (((((values 36 10 (2^36)).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_4 : ((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_5 : (((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_6 : ((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_7 : (((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_8 : ((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_9 : (((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_10 : ((((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_11 : (((((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_12 : ((((((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_13 : (((((((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem part_10_33_14 : (((((((((((((((values 36 10 (2^36)).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).all (fun x => (values 36 33 (2^36)).all fun y => Fast.pair 36 21618 10 33 x y) := by decide +kernel
private theorem pair_10_33 : Fast.cell 36 21618 10 33 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=17) part_10_33_0 ?_
  refine stitch36 (n:=17) part_10_33_1 ?_
  refine stitch36 (n:=17) part_10_33_2 ?_
  refine stitch36 (n:=17) part_10_33_3 ?_
  refine stitch36 (n:=17) part_10_33_4 ?_
  refine stitch36 (n:=17) part_10_33_5 ?_
  refine stitch36 (n:=17) part_10_33_6 ?_
  refine stitch36 (n:=17) part_10_33_7 ?_
  refine stitch36 (n:=17) part_10_33_8 ?_
  refine stitch36 (n:=17) part_10_33_9 ?_
  refine stitch36 (n:=17) part_10_33_10 ?_
  refine stitch36 (n:=17) part_10_33_11 ?_
  refine stitch36 (n:=17) part_10_33_12 ?_
  refine stitch36 (n:=17) part_10_33_13 ?_
  exact part_10_33_14
private theorem pair_10_37 : Fast.cell 36 21618 10 37 := by decide +kernel
private theorem part_10_39_0 : ((values 36 10 (2^36)).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_1 : (((values 36 10 (2^36)).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_2 : ((((values 36 10 (2^36)).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_3 : (((((values 36 10 (2^36)).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_4 : ((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_5 : (((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_6 : ((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_7 : (((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_8 : ((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_9 : (((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_10 : ((((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_11 : (((((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_12 : ((((((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_13 : (((((((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).take 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem part_10_39_14 : (((((((((((((((values 36 10 (2^36)).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).drop 18).all (fun x => (values 36 39 (2^36)).all fun y => Fast.pair 36 21618 10 39 x y) := by decide +kernel
private theorem pair_10_39 : Fast.cell 36 21618 10 39 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=18) part_10_39_0 ?_
  refine stitch36 (n:=18) part_10_39_1 ?_
  refine stitch36 (n:=18) part_10_39_2 ?_
  refine stitch36 (n:=18) part_10_39_3 ?_
  refine stitch36 (n:=18) part_10_39_4 ?_
  refine stitch36 (n:=18) part_10_39_5 ?_
  refine stitch36 (n:=18) part_10_39_6 ?_
  refine stitch36 (n:=18) part_10_39_7 ?_
  refine stitch36 (n:=18) part_10_39_8 ?_
  refine stitch36 (n:=18) part_10_39_9 ?_
  refine stitch36 (n:=18) part_10_39_10 ?_
  refine stitch36 (n:=18) part_10_39_11 ?_
  refine stitch36 (n:=18) part_10_39_12 ?_
  refine stitch36 (n:=18) part_10_39_13 ?_
  exact part_10_39_14
private theorem pair_10_41 : Fast.cell 36 21618 10 41 := by decide +kernel
private theorem pair_10_43 : Fast.cell 36 21618 10 43 := by decide +kernel
theorem band36_10 : (List.range (Nat.sqrt (21618/10)+1)).all (Fast.cell 36 21618 10) := by
  rw [show Nat.sqrt (21618/10) = 46 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46] : List ℕ).all (Fast.cell 36 21618 10) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_10_11, by decide +kernel, pair_10_13, by decide +kernel, by decide +kernel, by decide +kernel, pair_10_17, by decide +kernel, pair_10_19, by decide +kernel, pair_10_21, by decide +kernel, pair_10_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_10_29, by decide +kernel, pair_10_31, by decide +kernel, pair_10_33, by decide +kernel, by decide +kernel, by decide +kernel, pair_10_37, by decide +kernel, pair_10_39, by decide +kernel, pair_10_41, by decide +kernel, pair_10_43, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
end ABC3
