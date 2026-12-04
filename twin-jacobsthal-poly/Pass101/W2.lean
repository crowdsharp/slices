import Pass101.Segment
import Pass99.W2

namespace Subcubic.Pass101.W2
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params40 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(76,128), (76,128), (75,128), (75,128), (75,128), (74,128), (74,128), (74,128), (74,128), (73,128), (73,128), (73,128), (72,128), (72,128), (72,128), (71,122), (71,122), (71,122), (70,114), (70,114), (70,114), (70,114), (69,105), (69,105), (69,105), (68,97), (68,97), (68,97), (67,90), (67,90), (67,90), (66,84), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (57,40), (56,36), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19), (49,19), (49,19), (48,17), (48,17), (48,17), (48,17), (47,16), (47,16), (47,16), (46,14), (46,14), (46,14), (45,13), (45,13), (45,13), (44,11), (44,11), (44,11), (44,11), (43,10)]
  entries[r]?.getD (0,0)

private def pred40 (r : ℕ) : Prop :=
  Fits Pass99.W2.table (319+r) (params40 r).1
      (40*23025/10000) (42*23026/10000) (family (params40 r).2)
private instance (r : ℕ) : Decidable (pred40 r) := by unfold pred40; infer_instance

private theorem c40_0 : RangeHolds pred40 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c40_12 : RangeHolds pred40 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c40_24 : RangeHolds pred40 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c40_36 : RangeHolds pred40 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c40_48 : RangeHolds pred40 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c40_60 : RangeHolds pred40 60 72 := by
  apply range_of_fin
  decide +kernel

private theorem c40_72 : RangeHolds pred40 72 84 := by
  apply range_of_fin
  decide +kernel

private theorem c40_84 : RangeHolds pred40 84 96 := by
  apply range_of_fin
  decide +kernel

private theorem c40_96 : RangeHolds pred40 96 107 := by
  apply range_of_fin
  decide +kernel

private theorem fits40 (r : Fin 107) : pred40 r.val :=
  (show RangeHolds pred40 0 107 from (range_join (range_join (range_join c40_0 c40_12) (range_join c40_24 c40_36)) (range_join (range_join c40_48 c40_60) (range_join c40_72 (range_join c40_84 c40_96))))) r.val (Nat.zero_le _) r.isLt

private def params42 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(80,128), (80,128), (79,128), (79,128), (79,128), (78,128), (78,128), (78,128), (77,128), (77,128), (77,128), (76,128), (76,128), (76,128), (75,128), (75,128), (75,128), (74,128), (74,128), (74,128), (73,128), (73,128), (73,128), (72,128), (72,128), (72,128), (71,122), (71,122), (71,122), (70,114), (70,114), (70,114), (69,105), (69,105), (69,105), (68,97), (68,97), (68,97), (68,97), (67,90), (67,90), (67,90), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (56,36), (55,33), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19), (49,19), (49,19), (48,17), (48,17), (48,17), (47,16), (47,16), (47,16), (46,14), (46,14), (46,14), (45,13)]
  entries[r]?.getD (0,0)

private def pred42 (r : ℕ) : Prop :=
  Fits Pass99.W2.table (319+r) (params42 r).1
      (42*23025/10000) (43*23026/10000) (family (params42 r).2)
private instance (r : ℕ) : Decidable (pred42 r) := by unfold pred42; infer_instance

private theorem c42_0 : RangeHolds pred42 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c42_12 : RangeHolds pred42 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c42_24 : RangeHolds pred42 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c42_36 : RangeHolds pred42 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c42_48 : RangeHolds pred42 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c42_60 : RangeHolds pred42 60 72 := by
  apply range_of_fin
  decide +kernel

private theorem c42_72 : RangeHolds pred42 72 84 := by
  apply range_of_fin
  decide +kernel

private theorem c42_84 : RangeHolds pred42 84 96 := by
  apply range_of_fin
  decide +kernel

private theorem c42_96 : RangeHolds pred42 96 107 := by
  apply range_of_fin
  decide +kernel

private theorem fits42 (r : Fin 107) : pred42 r.val :=
  (show RangeHolds pred42 0 107 from (range_join (range_join (range_join c42_0 c42_12) (range_join c42_24 c42_36)) (range_join (range_join c42_48 c42_60) (range_join c42_72 (range_join c42_84 c42_96))))) r.val (Nat.zero_le _) r.isLt

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x))
    (j : Fin 480) (hj : 319≤j.val) (hu : j.val<426) : CellBound Pass99.W2.table 1 x j := by
  have ha : (Pass99.W2.table.a:ℝ)=siftExponent 1 := by norm_num [Pass99.W2.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^40≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^43 := hi.2
  by_cases h42 : X x ≤ (10:ℝ)^42
  · exact segment Pass99.W2.certified ha hx hi hlow h42 hj hu (fun r => params40 r.val) fits40
  exact segment Pass99.W2.certified ha hx hi (le_of_not_ge h42) hhigh hj hu (fun r => params42 r.val) fits42

end Subcubic.Pass101.W2
