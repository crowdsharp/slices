import Pass101.Segment
import Pass99.W3

namespace Subcubic.Pass101.W3
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params43 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(69,105), (69,105), (68,97), (68,97), (68,97), (67,90), (67,90), (67,90), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19), (49,19), (49,19), (48,17), (48,17), (48,17), (47,16), (47,16), (47,16), (46,14), (46,14)]
  entries[r]?.getD (0,0)

private def pred43 (r : ℕ) : Prop :=
  Fits Pass99.W3.table (358+r) (params43 r).1
      (43*23025/10000) (46*23026/10000) (family (params43 r).2)
private instance (r : ℕ) : Decidable (pred43 r) := by unfold pred43; infer_instance

private theorem c43_0 : RangeHolds pred43 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c43_12 : RangeHolds pred43 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c43_24 : RangeHolds pred43 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c43_36 : RangeHolds pred43 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c43_48 : RangeHolds pred43 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c43_60 : RangeHolds pred43 60 70 := by
  apply range_of_fin
  decide +kernel

private theorem fits43 (r : Fin 70) : pred43 r.val :=
  (show RangeHolds pred43 0 70 from (range_join (range_join c43_0 (range_join c43_12 c43_24)) (range_join c43_36 (range_join c43_48 c43_60)))) r.val (Nat.zero_le _) r.isLt

private def params46 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(74,128), (74,128), (73,128), (73,128), (73,128), (72,128), (72,128), (72,128), (71,122), (71,122), (70,114), (70,114), (70,114), (69,105), (69,105), (69,105), (68,97), (68,97), (68,97), (67,90), (67,90), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (61,56), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19)]
  entries[r]?.getD (0,0)

private def pred46 (r : ℕ) : Prop :=
  Fits Pass99.W3.table (358+r) (params46 r).1
      (46*23025/10000) (47*23026/10000) (family (params46 r).2)
private instance (r : ℕ) : Decidable (pred46 r) := by unfold pred46; infer_instance

private theorem c46_0 : RangeHolds pred46 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c46_12 : RangeHolds pred46 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c46_24 : RangeHolds pred46 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c46_36 : RangeHolds pred46 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c46_48 : RangeHolds pred46 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c46_60 : RangeHolds pred46 60 70 := by
  apply range_of_fin
  decide +kernel

private theorem fits46 (r : Fin 70) : pred46 r.val :=
  (show RangeHolds pred46 0 70 from (range_join (range_join c46_0 (range_join c46_12 c46_24)) (range_join c46_36 (range_join c46_48 c46_60)))) r.val (Nat.zero_le _) r.isLt

private def params47 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(76,128), (75,128), (75,128), (75,128), (74,128), (74,128), (73,128), (73,128), (73,128), (72,128), (72,128), (72,128), (71,122), (71,122), (71,122), (70,114), (70,114), (69,105), (69,105), (69,105), (68,97), (68,97), (68,97), (67,90), (67,90), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (61,56), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (53,28), (52,25), (52,25), (51,23), (51,23), (51,23), (50,21)]
  entries[r]?.getD (0,0)

private def pred47 (r : ℕ) : Prop :=
  Fits Pass99.W3.table (358+r) (params47 r).1
      (47*23025/10000) (48*23026/10000) (family (params47 r).2)
private instance (r : ℕ) : Decidable (pred47 r) := by unfold pred47; infer_instance

private theorem c47_0 : RangeHolds pred47 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c47_12 : RangeHolds pred47 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c47_24 : RangeHolds pred47 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c47_36 : RangeHolds pred47 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c47_48 : RangeHolds pred47 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c47_60 : RangeHolds pred47 60 70 := by
  apply range_of_fin
  decide +kernel

private theorem fits47 (r : Fin 70) : pred47 r.val :=
  (show RangeHolds pred47 0 70 from (range_join (range_join c47_0 (range_join c47_12 c47_24)) (range_join c47_36 (range_join c47_48 c47_60)))) r.val (Nat.zero_le _) r.isLt

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 2 (X x))
    (j : Fin 480) (hj : 358≤j.val) (hu : j.val<428) : CellBound Pass99.W3.table 2 x j := by
  have ha : (Pass99.W3.table.a:ℝ)=siftExponent 2 := by norm_num [Pass99.W3.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^43≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^48 := hi.2
  by_cases h46 : X x ≤ (10:ℝ)^46
  · exact segment Pass99.W3.certified ha hx hi hlow h46 hj hu (fun r => params43 r.val) fits43
  by_cases h47 : X x ≤ (10:ℝ)^47
  · exact segment Pass99.W3.certified ha hx hi (le_of_not_ge h46) h47 hj hu (fun r => params46 r.val) fits46
  exact segment Pass99.W3.certified ha hx hi (le_of_not_ge h47) hhigh hj hu (fun r => params47 r.val) fits47

end Subcubic.Pass101.W3
