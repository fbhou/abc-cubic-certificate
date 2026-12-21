import ABC3.Primorial
namespace ABC3
open ABC3.Small
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
private theorem stitch36 {a : List ℕ} {f : ℕ → Bool} {n : ℕ}
    (head : (a.take n).all f = true) (tail : (a.drop n).all f = true) : a.all f = true := by
  simpa only [List.take_append_drop] using
    (show (a.take n ++ a.drop n).all f = true by rw [List.all_append,head,tail]; rfl)

private theorem pair_1_1 : Fast.cell 36 21618 1 1 := by decide +kernel
private theorem pair_1_2 : Fast.cell 36 21618 1 2 := by decide +kernel
private theorem pair_1_3 : Fast.cell 36 21618 1 3 := by decide +kernel
private theorem pair_1_5 : Fast.cell 36 21618 1 5 := by decide +kernel
private theorem pair_1_6 : Fast.cell 36 21618 1 6 := by decide +kernel
private theorem pair_1_7 : Fast.cell 36 21618 1 7 := by decide +kernel
private theorem pair_1_10 : Fast.cell 36 21618 1 10 := by decide +kernel
private theorem pair_1_11 : Fast.cell 36 21618 1 11 := by decide +kernel
private theorem pair_1_13 : Fast.cell 36 21618 1 13 := by decide +kernel
private theorem pair_1_14 : Fast.cell 36 21618 1 14 := by decide +kernel
private theorem pair_1_15 : Fast.cell 36 21618 1 15 := by decide +kernel
private theorem pair_1_17 : Fast.cell 36 21618 1 17 := by decide +kernel
private theorem pair_1_19 : Fast.cell 36 21618 1 19 := by decide +kernel
private theorem pair_1_21 : Fast.cell 36 21618 1 21 := by decide +kernel
private theorem pair_1_22 : Fast.cell 36 21618 1 22 := by decide +kernel
private theorem pair_1_23 : Fast.cell 36 21618 1 23 := by decide +kernel
private theorem pair_1_26 : Fast.cell 36 21618 1 26 := by decide +kernel
private theorem pair_1_29 : Fast.cell 36 21618 1 29 := by decide +kernel
private theorem pair_1_30 : Fast.cell 36 21618 1 30 := by decide +kernel
private theorem pair_1_31 : Fast.cell 36 21618 1 31 := by decide +kernel
private theorem pair_1_33 : Fast.cell 36 21618 1 33 := by decide +kernel
private theorem pair_1_34 : Fast.cell 36 21618 1 34 := by decide +kernel
private theorem pair_1_35 : Fast.cell 36 21618 1 35 := by decide +kernel
private theorem pair_1_37 : Fast.cell 36 21618 1 37 := by decide +kernel
private theorem pair_1_38 : Fast.cell 36 21618 1 38 := by decide +kernel
private theorem pair_1_39 : Fast.cell 36 21618 1 39 := by decide +kernel
private theorem pair_1_41 : Fast.cell 36 21618 1 41 := by decide +kernel
private theorem pair_1_42 : Fast.cell 36 21618 1 42 := by decide +kernel
private theorem pair_1_43 : Fast.cell 36 21618 1 43 := by decide +kernel
private theorem pair_1_46 : Fast.cell 36 21618 1 46 := by decide +kernel
private theorem pair_1_47 : Fast.cell 36 21618 1 47 := by decide +kernel
private theorem pair_1_51 : Fast.cell 36 21618 1 51 := by decide +kernel
private theorem pair_1_53 : Fast.cell 36 21618 1 53 := by decide +kernel
private theorem pair_1_55 : Fast.cell 36 21618 1 55 := by decide +kernel
private theorem pair_1_57 : Fast.cell 36 21618 1 57 := by decide +kernel
private theorem pair_1_58 : Fast.cell 36 21618 1 58 := by decide +kernel
private theorem pair_1_59 : Fast.cell 36 21618 1 59 := by decide +kernel
private theorem pair_1_61 : Fast.cell 36 21618 1 61 := by decide +kernel
private theorem pair_1_62 : Fast.cell 36 21618 1 62 := by decide +kernel
private theorem pair_1_65 : Fast.cell 36 21618 1 65 := by decide +kernel
private theorem pair_1_66 : Fast.cell 36 21618 1 66 := by decide +kernel
private theorem pair_1_67 : Fast.cell 36 21618 1 67 := by decide +kernel
private theorem pair_1_69 : Fast.cell 36 21618 1 69 := by decide +kernel
private theorem pair_1_70 : Fast.cell 36 21618 1 70 := by decide +kernel
private theorem pair_1_71 : Fast.cell 36 21618 1 71 := by decide +kernel
private theorem pair_1_73 : Fast.cell 36 21618 1 73 := by decide +kernel
private theorem pair_1_74 : Fast.cell 36 21618 1 74 := by decide +kernel
private theorem pair_1_77 : Fast.cell 36 21618 1 77 := by decide +kernel
private theorem pair_1_78 : Fast.cell 36 21618 1 78 := by decide +kernel
private theorem pair_1_79 : Fast.cell 36 21618 1 79 := by decide +kernel
private theorem pair_1_82 : Fast.cell 36 21618 1 82 := by decide +kernel
private theorem pair_1_83 : Fast.cell 36 21618 1 83 := by decide +kernel
private theorem pair_1_85 : Fast.cell 36 21618 1 85 := by decide +kernel
private theorem pair_1_86 : Fast.cell 36 21618 1 86 := by decide +kernel
private theorem pair_1_87 : Fast.cell 36 21618 1 87 := by decide +kernel
private theorem pair_1_89 : Fast.cell 36 21618 1 89 := by decide +kernel
private theorem pair_1_91 : Fast.cell 36 21618 1 91 := by decide +kernel
private theorem pair_1_93 : Fast.cell 36 21618 1 93 := by decide +kernel
private theorem pair_1_94 : Fast.cell 36 21618 1 94 := by decide +kernel
private theorem pair_1_95 : Fast.cell 36 21618 1 95 := by decide +kernel
private theorem pair_1_97 : Fast.cell 36 21618 1 97 := by decide +kernel
private theorem pair_1_101 : Fast.cell 36 21618 1 101 := by decide +kernel
private theorem pair_1_102 : Fast.cell 36 21618 1 102 := by decide +kernel
private theorem pair_1_103 : Fast.cell 36 21618 1 103 := by decide +kernel
private theorem pair_1_105 : Fast.cell 36 21618 1 105 := by decide +kernel
private theorem pair_1_106 : Fast.cell 36 21618 1 106 := by decide +kernel
private theorem pair_1_107 : Fast.cell 36 21618 1 107 := by decide +kernel
private theorem pair_1_109 : Fast.cell 36 21618 1 109 := by decide +kernel
private theorem pair_1_110 : Fast.cell 36 21618 1 110 := by decide +kernel
private theorem pair_1_111 : Fast.cell 36 21618 1 111 := by decide +kernel
private theorem pair_1_113 : Fast.cell 36 21618 1 113 := by decide +kernel
private theorem pair_1_114 : Fast.cell 36 21618 1 114 := by decide +kernel
private theorem pair_1_115 : Fast.cell 36 21618 1 115 := by decide +kernel
private theorem pair_1_118 : Fast.cell 36 21618 1 118 := by decide +kernel
private theorem pair_1_119 : Fast.cell 36 21618 1 119 := by decide +kernel
private theorem pair_1_122 : Fast.cell 36 21618 1 122 := by decide +kernel
private theorem pair_1_123 : Fast.cell 36 21618 1 123 := by decide +kernel
private theorem pair_1_127 : Fast.cell 36 21618 1 127 := by decide +kernel
private theorem pair_1_129 : Fast.cell 36 21618 1 129 := by decide +kernel
private theorem pair_1_130 : Fast.cell 36 21618 1 130 := by decide +kernel
private theorem pair_1_131 : Fast.cell 36 21618 1 131 := by decide +kernel
private theorem pair_1_133 : Fast.cell 36 21618 1 133 := by decide +kernel
private theorem pair_1_134 : Fast.cell 36 21618 1 134 := by decide +kernel
private theorem pair_1_137 : Fast.cell 36 21618 1 137 := by decide +kernel
private theorem pair_1_138 : Fast.cell 36 21618 1 138 := by decide +kernel
private theorem pair_1_139 : Fast.cell 36 21618 1 139 := by decide +kernel
private theorem pair_1_141 : Fast.cell 36 21618 1 141 := by decide +kernel
private theorem pair_1_142 : Fast.cell 36 21618 1 142 := by decide +kernel
private theorem pair_1_143 : Fast.cell 36 21618 1 143 := by decide +kernel
private theorem pair_1_145 : Fast.cell 36 21618 1 145 := by decide +kernel
private theorem pair_1_146 : Fast.cell 36 21618 1 146 := by decide +kernel
theorem band36_1 : (List.range (Nat.sqrt (21618/1)+1)).all (Fast.cell 36 21618 1) := by
  rw [show Nat.sqrt (21618/1) = 147 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147] : List ℕ).all (Fast.cell 36 21618 1) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, pair_1_1, pair_1_2, pair_1_3, by decide +kernel, pair_1_5, pair_1_6, pair_1_7, by decide +kernel, by decide +kernel, pair_1_10, pair_1_11, by decide +kernel, pair_1_13, pair_1_14, pair_1_15, by decide +kernel, pair_1_17, by decide +kernel, pair_1_19, by decide +kernel, pair_1_21, pair_1_22, pair_1_23, by decide +kernel, by decide +kernel, pair_1_26, by decide +kernel, by decide +kernel, pair_1_29, pair_1_30, pair_1_31, by decide +kernel, pair_1_33, pair_1_34, pair_1_35, by decide +kernel, pair_1_37, pair_1_38, pair_1_39, by decide +kernel, pair_1_41, pair_1_42, pair_1_43, by decide +kernel, by decide +kernel, pair_1_46, pair_1_47, by decide +kernel, by decide +kernel, by decide +kernel, pair_1_51, by decide +kernel, pair_1_53, by decide +kernel, pair_1_55, by decide +kernel, pair_1_57, pair_1_58, pair_1_59, by decide +kernel, pair_1_61, pair_1_62, by decide +kernel, by decide +kernel, pair_1_65, pair_1_66, pair_1_67, by decide +kernel, pair_1_69, pair_1_70, pair_1_71, by decide +kernel, pair_1_73, pair_1_74, by decide +kernel, by decide +kernel, pair_1_77, pair_1_78, pair_1_79, by decide +kernel, by decide +kernel, pair_1_82, pair_1_83, by decide +kernel, pair_1_85, pair_1_86, pair_1_87, by decide +kernel, pair_1_89, by decide +kernel, pair_1_91, by decide +kernel, pair_1_93, pair_1_94, pair_1_95, by decide +kernel, pair_1_97, by decide +kernel, by decide +kernel, by decide +kernel, pair_1_101, pair_1_102, pair_1_103, by decide +kernel, pair_1_105, pair_1_106, pair_1_107, by decide +kernel, pair_1_109, pair_1_110, pair_1_111, by decide +kernel, pair_1_113, pair_1_114, pair_1_115, by decide +kernel, by decide +kernel, pair_1_118, pair_1_119, by decide +kernel, by decide +kernel, pair_1_122, pair_1_123, by decide +kernel, by decide +kernel, by decide +kernel, pair_1_127, by decide +kernel, pair_1_129, pair_1_130, pair_1_131, by decide +kernel, pair_1_133, pair_1_134, by decide +kernel, by decide +kernel, pair_1_137, pair_1_138, pair_1_139, by decide +kernel, pair_1_141, pair_1_142, pair_1_143, by decide +kernel, pair_1_145, pair_1_146, by decide +kernel, True.intro⟩
private theorem pair_11_13 : Fast.cell 36 21618 11 13 := by decide +kernel
private theorem part_11_14_0 : ((values 36 11 (2^36)).take 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 11 14 x y) := by decide +kernel
private theorem part_11_14_1 : ((values 36 11 (2^36)).drop 8).all (fun x => (values 36 14 (2^36)).all fun y => Fast.pair 36 21618 11 14 x y) := by decide +kernel
private theorem pair_11_14 : Fast.cell 36 21618 11 14 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=8) part_11_14_0 ?_
  exact part_11_14_1
private theorem pair_11_15 : Fast.cell 36 21618 11 15 := by decide +kernel
private theorem pair_11_17 : Fast.cell 36 21618 11 17 := by decide +kernel
private theorem pair_11_19 : Fast.cell 36 21618 11 19 := by decide +kernel
private theorem pair_11_21 : Fast.cell 36 21618 11 21 := by decide +kernel
private theorem pair_11_23 : Fast.cell 36 21618 11 23 := by decide +kernel
private theorem pair_11_26 : Fast.cell 36 21618 11 26 := by decide +kernel
private theorem pair_11_29 : Fast.cell 36 21618 11 29 := by decide +kernel
private theorem part_11_30_0 : ((values 36 11 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_1 : (((values 36 11 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_2 : ((((values 36 11 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_3 : (((((values 36 11 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_4 : ((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_5 : (((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_6 : ((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_7 : (((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_8 : ((((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem part_11_30_9 : ((((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 11 30 x y) := by decide +kernel
private theorem pair_11_30 : Fast.cell 36 21618 11 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_11_30_0 ?_
  refine stitch36 (n:=1) part_11_30_1 ?_
  refine stitch36 (n:=1) part_11_30_2 ?_
  refine stitch36 (n:=1) part_11_30_3 ?_
  refine stitch36 (n:=1) part_11_30_4 ?_
  refine stitch36 (n:=1) part_11_30_5 ?_
  refine stitch36 (n:=1) part_11_30_6 ?_
  refine stitch36 (n:=1) part_11_30_7 ?_
  refine stitch36 (n:=1) part_11_30_8 ?_
  exact part_11_30_9
private theorem pair_11_31 : Fast.cell 36 21618 11 31 := by decide +kernel
private theorem pair_11_34 : Fast.cell 36 21618 11 34 := by decide +kernel
private theorem pair_11_35 : Fast.cell 36 21618 11 35 := by decide +kernel
private theorem pair_11_37 : Fast.cell 36 21618 11 37 := by decide +kernel
private theorem pair_11_38 : Fast.cell 36 21618 11 38 := by decide +kernel
private theorem pair_11_39 : Fast.cell 36 21618 11 39 := by decide +kernel
private theorem pair_11_41 : Fast.cell 36 21618 11 41 := by decide +kernel
private theorem part_11_42_0 : ((values 36 11 (2^36)).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_1 : (((values 36 11 (2^36)).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_2 : ((((values 36 11 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_3 : (((((values 36 11 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_4 : ((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_5 : (((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_6 : ((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_7 : (((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_8 : ((((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem part_11_42_9 : ((((((((((values 36 11 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 42 (2^36)).all fun y => Fast.pair 36 21618 11 42 x y) := by decide +kernel
private theorem pair_11_42 : Fast.cell 36 21618 11 42 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_11_42_0 ?_
  refine stitch36 (n:=1) part_11_42_1 ?_
  refine stitch36 (n:=1) part_11_42_2 ?_
  refine stitch36 (n:=1) part_11_42_3 ?_
  refine stitch36 (n:=1) part_11_42_4 ?_
  refine stitch36 (n:=1) part_11_42_5 ?_
  refine stitch36 (n:=1) part_11_42_6 ?_
  refine stitch36 (n:=1) part_11_42_7 ?_
  refine stitch36 (n:=1) part_11_42_8 ?_
  exact part_11_42_9
private theorem pair_11_43 : Fast.cell 36 21618 11 43 := by decide +kernel
theorem band36_11 : (List.range (Nat.sqrt (21618/11)+1)).all (Fast.cell 36 21618 11) := by
  rw [show Nat.sqrt (21618/11) = 44 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] : List ℕ).all (Fast.cell 36 21618 11) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_11_13, pair_11_14, pair_11_15, by decide +kernel, pair_11_17, by decide +kernel, pair_11_19, by decide +kernel, pair_11_21, by decide +kernel, pair_11_23, by decide +kernel, by decide +kernel, pair_11_26, by decide +kernel, by decide +kernel, pair_11_29, pair_11_30, pair_11_31, by decide +kernel, by decide +kernel, pair_11_34, pair_11_35, by decide +kernel, pair_11_37, pair_11_38, pair_11_39, by decide +kernel, pair_11_41, pair_11_42, pair_11_43, by decide +kernel, True.intro⟩
theorem band36_16 : (List.range (Nat.sqrt (21618/16)+1)).all (Fast.cell 36 21618 16) := by
  rw [show Nat.sqrt (21618/16) = 36 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] : List ℕ).all (Fast.cell 36 21618 16) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, True.intro⟩
private theorem pair_17_19 : Fast.cell 36 21618 17 19 := by decide +kernel
private theorem pair_17_21 : Fast.cell 36 21618 17 21 := by decide +kernel
private theorem pair_17_22 : Fast.cell 36 21618 17 22 := by decide +kernel
private theorem pair_17_23 : Fast.cell 36 21618 17 23 := by decide +kernel
private theorem pair_17_26 : Fast.cell 36 21618 17 26 := by decide +kernel
private theorem pair_17_29 : Fast.cell 36 21618 17 29 := by decide +kernel
private theorem part_17_30_0 : ((values 36 17 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_1 : (((values 36 17 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_2 : ((((values 36 17 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_3 : (((((values 36 17 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_4 : ((((((values 36 17 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_5 : (((((((values 36 17 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_6 : ((((((((values 36 17 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem part_17_30_7 : ((((((((values 36 17 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 17 30 x y) := by decide +kernel
private theorem pair_17_30 : Fast.cell 36 21618 17 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_17_30_0 ?_
  refine stitch36 (n:=1) part_17_30_1 ?_
  refine stitch36 (n:=1) part_17_30_2 ?_
  refine stitch36 (n:=1) part_17_30_3 ?_
  refine stitch36 (n:=1) part_17_30_4 ?_
  refine stitch36 (n:=1) part_17_30_5 ?_
  refine stitch36 (n:=1) part_17_30_6 ?_
  exact part_17_30_7
private theorem pair_17_31 : Fast.cell 36 21618 17 31 := by decide +kernel
private theorem pair_17_33 : Fast.cell 36 21618 17 33 := by decide +kernel
private theorem pair_17_35 : Fast.cell 36 21618 17 35 := by decide +kernel
theorem band36_17 : (List.range (Nat.sqrt (21618/17)+1)).all (Fast.cell 36 21618 17) := by
  rw [show Nat.sqrt (21618/17) = 35 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] : List ℕ).all (Fast.cell 36 21618 17) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_17_19, by decide +kernel, pair_17_21, pair_17_22, pair_17_23, by decide +kernel, by decide +kernel, pair_17_26, by decide +kernel, by decide +kernel, pair_17_29, pair_17_30, pair_17_31, by decide +kernel, pair_17_33, by decide +kernel, pair_17_35, True.intro⟩
private theorem pair_22_23 : Fast.cell 36 21618 22 23 := by decide +kernel
private theorem pair_22_29 : Fast.cell 36 21618 22 29 := by decide +kernel
private theorem pair_22_31 : Fast.cell 36 21618 22 31 := by decide +kernel
theorem band36_22 : (List.range (Nat.sqrt (21618/22)+1)).all (Fast.cell 36 21618 22) := by
  rw [show Nat.sqrt (21618/22) = 31 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List ℕ).all (Fast.cell 36 21618 22) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_22_23, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_22_29, by decide +kernel, pair_22_31, True.intro⟩
private theorem pair_23_26 : Fast.cell 36 21618 23 26 := by decide +kernel
private theorem pair_23_29 : Fast.cell 36 21618 23 29 := by decide +kernel
private theorem part_23_30_0 : ((values 36 23 (2^36)).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_1 : (((values 36 23 (2^36)).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_2 : ((((values 36 23 (2^36)).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_3 : (((((values 36 23 (2^36)).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_4 : ((((((values 36 23 (2^36)).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_5 : (((((((values 36 23 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).take 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem part_23_30_6 : (((((((values 36 23 (2^36)).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1).all (fun x => (values 36 30 (2^36)).all fun y => Fast.pair 36 21618 23 30 x y) := by decide +kernel
private theorem pair_23_30 : Fast.cell 36 21618 23 30 := by
  unfold Fast.cell
  rw [Bool.or_eq_true]
  apply Or.inr
  refine stitch36 (n:=1) part_23_30_0 ?_
  refine stitch36 (n:=1) part_23_30_1 ?_
  refine stitch36 (n:=1) part_23_30_2 ?_
  refine stitch36 (n:=1) part_23_30_3 ?_
  refine stitch36 (n:=1) part_23_30_4 ?_
  refine stitch36 (n:=1) part_23_30_5 ?_
  exact part_23_30_6
theorem band36_23 : (List.range (Nat.sqrt (21618/23)+1)).all (Fast.cell 36 21618 23) := by
  rw [show Nat.sqrt (21618/23) = 30 by decide +kernel]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ).all (Fast.cell 36 21618 23) = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pair_23_26, by decide +kernel, by decide +kernel, pair_23_29, pair_23_30, True.intro⟩
end ABC3
