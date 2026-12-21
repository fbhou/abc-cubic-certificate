import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

private theorem part_6_7_0 : ((values 36 6 (2^36)).take 150).all (fun x => (values 36 7 (2^36)).all fun y => Fast.pair 36 21618 6 7 x y) := by decide +kernel
private theorem part_6_7_1 : (((values 36 6 (2^36)).drop 150).take 150).all (fun x => (values 36 7 (2^36)).all fun y => Fast.pair 36 21618 6 7 x y) := by decide +kernel
private theorem part_6_7_2 : (((values 36 6 (2^36)).drop 150).drop 150).all (fun x => (values 36 7 (2^36)).all fun y => Fast.pair 36 21618 6 7 x y) := by decide +kernel
private theorem pair_6_7 : Fast.cell 36 21618 6 7 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=150) part_6_7_0 ?_
  refine stitch36 (n:=150) part_6_7_1 ?_
  exact part_6_7_2
private theorem part_6_11_0 : ((values 36 6 (2^36)).take 180).all (fun x => (values 36 11 (2^36)).all fun y => Fast.pair 36 21618 6 11 x y) := by decide +kernel
private theorem part_6_11_1 : (((values 36 6 (2^36)).drop 180).take 180).all (fun x => (values 36 11 (2^36)).all fun y => Fast.pair 36 21618 6 11 x y) := by decide +kernel
private theorem part_6_11_2 : (((values 36 6 (2^36)).drop 180).drop 180).all (fun x => (values 36 11 (2^36)).all fun y => Fast.pair 36 21618 6 11 x y) := by decide +kernel
private theorem pair_6_11 : Fast.cell 36 21618 6 11 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=180) part_6_11_0 ?_
  refine stitch36 (n:=180) part_6_11_1 ?_
  exact part_6_11_2
private theorem part_6_13_0 : ((values 36 6 (2^36)).take 200).all (fun x => (values 36 13 (2^36)).all fun y => Fast.pair 36 21618 6 13 x y) := by decide +kernel
private theorem part_6_13_1 : ((values 36 6 (2^36)).drop 200).all (fun x => (values 36 13 (2^36)).all fun y => Fast.pair 36 21618 6 13 x y) := by decide +kernel
private theorem pair_6_13 : Fast.cell 36 21618 6 13 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=200) part_6_13_0 ?_
  exact part_6_13_1
private theorem part_6_17_0 : ((values 36 6 (2^36)).take 225).all (fun x => (values 36 17 (2^36)).all fun y => Fast.pair 36 21618 6 17 x y) := by decide +kernel
private theorem part_6_17_1 : ((values 36 6 (2^36)).drop 225).all (fun x => (values 36 17 (2^36)).all fun y => Fast.pair 36 21618 6 17 x y) := by decide +kernel
private theorem pair_6_17 : Fast.cell 36 21618 6 17 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=225) part_6_17_0 ?_
  exact part_6_17_1
private theorem part_6_19_0 : ((values 36 6 (2^36)).take 225).all (fun x => (values 36 19 (2^36)).all fun y => Fast.pair 36 21618 6 19 x y) := by decide +kernel
private theorem part_6_19_1 : ((values 36 6 (2^36)).drop 225).all (fun x => (values 36 19 (2^36)).all fun y => Fast.pair 36 21618 6 19 x y) := by decide +kernel
private theorem pair_6_19 : Fast.cell 36 21618 6 19 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=225) part_6_19_0 ?_
  exact part_6_19_1
private theorem part_6_23_0 : ((values 36 6 (2^36)).take 257).all (fun x => (values 36 23 (2^36)).all fun y => Fast.pair 36 21618 6 23 x y) := by decide +kernel
private theorem part_6_23_1 : ((values 36 6 (2^36)).drop 257).all (fun x => (values 36 23 (2^36)).all fun y => Fast.pair 36 21618 6 23 x y) := by decide +kernel
private theorem pair_6_23 : Fast.cell 36 21618 6 23 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=257) part_6_23_0 ?_
  exact part_6_23_1
private theorem part_6_29_0 : ((values 36 6 (2^36)).take 257).all (fun x => (values 36 29 (2^36)).all fun y => Fast.pair 36 21618 6 29 x y) := by decide +kernel
private theorem part_6_29_1 : ((values 36 6 (2^36)).drop 257).all (fun x => (values 36 29 (2^36)).all fun y => Fast.pair 36 21618 6 29 x y) := by decide +kernel
private theorem pair_6_29 : Fast.cell 36 21618 6 29 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=257) part_6_29_0 ?_
  exact part_6_29_1
private theorem part_6_31_0 : ((values 36 6 (2^36)).take 257).all (fun x => (values 36 31 (2^36)).all fun y => Fast.pair 36 21618 6 31 x y) := by decide +kernel
private theorem part_6_31_1 : ((values 36 6 (2^36)).drop 257).all (fun x => (values 36 31 (2^36)).all fun y => Fast.pair 36 21618 6 31 x y) := by decide +kernel
private theorem pair_6_31 : Fast.cell 36 21618 6 31 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=257) part_6_31_0 ?_
  exact part_6_31_1
private theorem part_6_35_0 : ((values 36 6 (2^36)).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_1 : (((values 36 6 (2^36)).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_2 : ((((values 36 6 (2^36)).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_3 : (((((values 36 6 (2^36)).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_4 : ((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_5 : (((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_6 : ((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_7 : (((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_8 : ((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_9 : (((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_10 : ((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_11 : (((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_12 : ((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_13 : (((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_14 : ((((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_15 : (((((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_16 : ((((((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_17 : (((((((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).take 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem part_6_35_18 : (((((((((((((((((((values 36 6 (2^36)).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).drop 20).all (fun x => (values 36 35 (2^36)).all fun y => Fast.pair 36 21618 6 35 x y) := by decide +kernel
private theorem pair_6_35 : Fast.cell 36 21618 6 35 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=20) part_6_35_0 ?_
  refine stitch36 (n:=20) part_6_35_1 ?_
  refine stitch36 (n:=20) part_6_35_2 ?_
  refine stitch36 (n:=20) part_6_35_3 ?_
  refine stitch36 (n:=20) part_6_35_4 ?_
  refine stitch36 (n:=20) part_6_35_5 ?_
  refine stitch36 (n:=20) part_6_35_6 ?_
  refine stitch36 (n:=20) part_6_35_7 ?_
  refine stitch36 (n:=20) part_6_35_8 ?_
  refine stitch36 (n:=20) part_6_35_9 ?_
  refine stitch36 (n:=20) part_6_35_10 ?_
  refine stitch36 (n:=20) part_6_35_11 ?_
  refine stitch36 (n:=20) part_6_35_12 ?_
  refine stitch36 (n:=20) part_6_35_13 ?_
  refine stitch36 (n:=20) part_6_35_14 ?_
  refine stitch36 (n:=20) part_6_35_15 ?_
  refine stitch36 (n:=20) part_6_35_16 ?_
  refine stitch36 (n:=20) part_6_35_17 ?_
  exact part_6_35_18
private theorem part_6_37_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 37 (2^36)).all fun y => Fast.pair 36 21618 6 37 x y) := by decide +kernel
private theorem part_6_37_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 37 (2^36)).all fun y => Fast.pair 36 21618 6 37 x y) := by decide +kernel
private theorem pair_6_37 : Fast.cell 36 21618 6 37 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_37_0 ?_
  exact part_6_37_1
private theorem part_6_41_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 41 (2^36)).all fun y => Fast.pair 36 21618 6 41 x y) := by decide +kernel
private theorem part_6_41_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 41 (2^36)).all fun y => Fast.pair 36 21618 6 41 x y) := by decide +kernel
private theorem pair_6_41 : Fast.cell 36 21618 6 41 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_41_0 ?_
  exact part_6_41_1
private theorem part_6_43_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 43 (2^36)).all fun y => Fast.pair 36 21618 6 43 x y) := by decide +kernel
private theorem part_6_43_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 43 (2^36)).all fun y => Fast.pair 36 21618 6 43 x y) := by decide +kernel
private theorem pair_6_43 : Fast.cell 36 21618 6 43 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_43_0 ?_
  exact part_6_43_1
private theorem part_6_47_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 47 (2^36)).all fun y => Fast.pair 36 21618 6 47 x y) := by decide +kernel
private theorem part_6_47_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 47 (2^36)).all fun y => Fast.pair 36 21618 6 47 x y) := by decide +kernel
private theorem pair_6_47 : Fast.cell 36 21618 6 47 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_47_0 ?_
  exact part_6_47_1
private theorem part_6_53_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 53 (2^36)).all fun y => Fast.pair 36 21618 6 53 x y) := by decide +kernel
private theorem part_6_53_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 53 (2^36)).all fun y => Fast.pair 36 21618 6 53 x y) := by decide +kernel
private theorem pair_6_53 : Fast.cell 36 21618 6 53 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_53_0 ?_
  exact part_6_53_1
private theorem part_6_55_0 : ((values 36 6 (2^36)).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_1 : (((values 36 6 (2^36)).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_2 : ((((values 36 6 (2^36)).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_3 : (((((values 36 6 (2^36)).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_4 : ((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_5 : (((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_6 : ((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_7 : (((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_8 : ((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_9 : (((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_10 : ((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_11 : (((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_12 : ((((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_13 : (((((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_14 : ((((((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).take 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem part_6_55_15 : ((((((((((((((((values 36 6 (2^36)).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).drop 25).all (fun x => (values 36 55 (2^36)).all fun y => Fast.pair 36 21618 6 55 x y) := by decide +kernel
private theorem pair_6_55 : Fast.cell 36 21618 6 55 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=25) part_6_55_0 ?_
  refine stitch36 (n:=25) part_6_55_1 ?_
  refine stitch36 (n:=25) part_6_55_2 ?_
  refine stitch36 (n:=25) part_6_55_3 ?_
  refine stitch36 (n:=25) part_6_55_4 ?_
  refine stitch36 (n:=25) part_6_55_5 ?_
  refine stitch36 (n:=25) part_6_55_6 ?_
  refine stitch36 (n:=25) part_6_55_7 ?_
  refine stitch36 (n:=25) part_6_55_8 ?_
  refine stitch36 (n:=25) part_6_55_9 ?_
  refine stitch36 (n:=25) part_6_55_10 ?_
  refine stitch36 (n:=25) part_6_55_11 ?_
  refine stitch36 (n:=25) part_6_55_12 ?_
  refine stitch36 (n:=25) part_6_55_13 ?_
  refine stitch36 (n:=25) part_6_55_14 ?_
  exact part_6_55_15
private theorem part_6_59_0 : ((values 36 6 (2^36)).take 300).all (fun x => (values 36 59 (2^36)).all fun y => Fast.pair 36 21618 6 59 x y) := by decide +kernel
private theorem part_6_59_1 : ((values 36 6 (2^36)).drop 300).all (fun x => (values 36 59 (2^36)).all fun y => Fast.pair 36 21618 6 59 x y) := by decide +kernel
private theorem pair_6_59 : Fast.cell 36 21618 6 59 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=300) part_6_59_0 ?_
  exact part_6_59_1
theorem band36_6 : (List.range (Nat.sqrt (21618/6)+1)).all (Fast.cell 36 21618 6) := by
  rw [show Nat.sqrt (21618/6) = 60 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : List ℕ).all (Fast.cell 36 21618 6) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_7, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_11, by decide +kernel, pair_6_13, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_17, by decide +kernel, pair_6_19, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_29, by decide +kernel, pair_6_31, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_35, by decide +kernel, pair_6_37, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_41, by decide +kernel, pair_6_43, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_47, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_53, by decide +kernel, pair_6_55, by decide +kernel, by decide +kernel, by decide +kernel, pair_6_59, by decide +kernel, True.intro⟩
end ABC3
