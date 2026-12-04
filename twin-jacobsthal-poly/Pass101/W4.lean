import Pass101.Segment
import Pass99.W4

namespace Subcubic.Pass101.W4
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params48 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(65,77), (65,77), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19), (49,19), (49,19), (48,17), (48,17), (47,16), (47,16), (47,16), (46,14), (46,14), (46,14), (45,13), (45,13), (44,11), (44,11), (44,11), (43,10)]
  entries[r]?.getD (0,0)

private def pred48 (r : ℕ) : Prop :=
  Fits Pass99.W4.table (386+r) (params48 r).1
      (48*23025/10000) (53*23026/10000) (family (params48 r).2)
private instance (r : ℕ) : Decidable (pred48 r) := by unfold pred48; infer_instance

private theorem c48_0 : RangeHolds pred48 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c48_12 : RangeHolds pred48 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c48_24 : RangeHolds pred48 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c48_36 : RangeHolds pred48 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c48_48 : RangeHolds pred48 48 58 := by
  apply range_of_fin
  decide +kernel

private theorem fits48 (r : Fin 58) : pred48 r.val :=
  (show RangeHolds pred48 0 58 from (range_join (range_join c48_0 c48_12) (range_join c48_24 (range_join c48_36 c48_48)))) r.val (Nat.zero_le _) r.isLt

private def params53 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(72,128), (71,122), (71,122), (71,122), (70,114), (70,114), (69,105), (69,105), (68,97), (68,97), (68,97), (67,90), (67,90), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (50,21), (50,21), (49,19), (49,19), (49,19), (48,17), (48,17)]
  entries[r]?.getD (0,0)

private def pred53 (r : ℕ) : Prop :=
  Fits Pass99.W4.table (386+r) (params53 r).1
      (53*23025/10000) (56*23026/10000) (family (params53 r).2)
private instance (r : ℕ) : Decidable (pred53 r) := by unfold pred53; infer_instance

private theorem c53_0 : RangeHolds pred53 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c53_12 : RangeHolds pred53 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c53_24 : RangeHolds pred53 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c53_36 : RangeHolds pred53 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c53_48 : RangeHolds pred53 48 58 := by
  apply range_of_fin
  decide +kernel

private theorem fits53 (r : Fin 58) : pred53 r.val :=
  (show RangeHolds pred53 0 58 from (range_join (range_join c53_0 c53_12) (range_join c53_24 (range_join c53_36 c53_48)))) r.val (Nat.zero_le _) r.isLt

private def params56 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(76,128), (75,128), (75,128), (75,128), (74,128), (74,128), (73,128), (73,128), (72,128), (72,128), (71,122), (71,122), (71,122), (70,114), (70,114), (69,105), (69,105), (68,97), (68,97), (67,90), (67,90), (67,90), (66,84), (66,84), (65,77), (65,77), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (61,56), (61,56), (60,51), (60,51), (59,47), (59,47), (59,47), (58,42), (58,42), (57,40), (57,40), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (53,28), (53,28), (52,25), (52,25), (51,23), (51,23), (50,21)]
  entries[r]?.getD (0,0)

private def pred56 (r : ℕ) : Prop :=
  Fits Pass99.W4.table (386+r) (params56 r).1
      (56*23025/10000) (57*23026/10000) (family (params56 r).2)
private instance (r : ℕ) : Decidable (pred56 r) := by unfold pred56; infer_instance

private theorem c56_0 : RangeHolds pred56 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c56_12 : RangeHolds pred56 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c56_24 : RangeHolds pred56 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c56_36 : RangeHolds pred56 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c56_48 : RangeHolds pred56 48 58 := by
  apply range_of_fin
  decide +kernel

private theorem fits56 (r : Fin 58) : pred56 r.val :=
  (show RangeHolds pred56 0 58 from (range_join (range_join c56_0 c56_12) (range_join c56_24 (range_join c56_36 c56_48)))) r.val (Nat.zero_le _) r.isLt

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 3 (X x))
    (j : Fin 480) (hj : 386≤j.val) (hu : j.val<444) : CellBound Pass99.W4.table 3 x j := by
  have ha : (Pass99.W4.table.a:ℝ)=siftExponent 3 := by norm_num [Pass99.W4.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^48≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^57 := hi.2
  by_cases h53 : X x ≤ (10:ℝ)^53
  · exact segment Pass99.W4.certified ha hx hi hlow h53 hj hu (fun r => params48 r.val) fits48
  by_cases h56 : X x ≤ (10:ℝ)^56
  · exact segment Pass99.W4.certified ha hx hi (le_of_not_ge h53) h56 hj hu (fun r => params53 r.val) fits53
  exact segment Pass99.W4.certified ha hx hi (le_of_not_ge h56) hhigh hj hu (fun r => params56 r.val) fits56

end Subcubic.Pass101.W4
