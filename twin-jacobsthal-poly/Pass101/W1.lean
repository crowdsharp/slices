import Pass101.Segment
import Pass99.W1

namespace Subcubic.Pass101.W1
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params38 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(76,128), (76,128), (76,128), (76,128), (75,128), (75,128), (75,128), (74,128), (74,128), (74,128), (73,128), (73,128), (73,128), (73,128), (72,128), (72,128), (72,128), (71,122), (71,122), (71,122), (71,122), (70,114), (70,114), (70,114), (69,105), (69,105), (69,105), (68,97), (68,97), (68,97), (68,97), (67,90), (67,90), (67,90), (66,84), (66,84), (66,84), (66,84), (65,77), (65,77), (65,77), (64,71), (64,71), (64,71), (64,71), (63,65), (63,65), (63,65), (62,60), (62,60), (62,60), (61,56), (61,56), (61,56), (61,56), (60,51), (60,51), (60,51), (59,47), (59,47), (59,47), (59,47), (58,42), (58,42), (58,42), (57,40), (57,40), (57,40), (56,36), (56,36), (56,36), (56,36), (55,33), (55,33), (55,33), (54,30), (54,30), (54,30), (54,30), (53,28), (53,28), (53,28), (52,25), (52,25), (52,25), (51,23), (51,23), (51,23), (51,23), (50,21), (50,21), (50,21), (49,19), (49,19), (49,19), (49,19), (48,17), (48,17), (48,17), (47,16), (47,16), (47,16), (47,16), (46,14), (46,14), (46,14), (45,13), (45,13), (45,13), (44,11), (44,11)]
  entries[r]?.getD (0,0)

private def pred38 (r : ℕ) : Prop :=
  Fits Pass99.W1.table (304+r) (params38 r).1
      (38*23025/10000) (40*23026/10000) (family (params38 r).2)
private instance (r : ℕ) : Decidable (pred38 r) := by unfold pred38; infer_instance

private theorem c38_0 : RangeHolds pred38 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c38_12 : RangeHolds pred38 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c38_24 : RangeHolds pred38 24 36 := by
  apply range_of_fin
  decide +kernel

private theorem c38_36 : RangeHolds pred38 36 48 := by
  apply range_of_fin
  decide +kernel

private theorem c38_48 : RangeHolds pred38 48 60 := by
  apply range_of_fin
  decide +kernel

private theorem c38_60 : RangeHolds pred38 60 72 := by
  apply range_of_fin
  decide +kernel

private theorem c38_72 : RangeHolds pred38 72 84 := by
  apply range_of_fin
  decide +kernel

private theorem c38_84 : RangeHolds pred38 84 96 := by
  apply range_of_fin
  decide +kernel

private theorem c38_96 : RangeHolds pred38 96 108 := by
  apply range_of_fin
  decide +kernel

private theorem c38_108 : RangeHolds pred38 108 111 := by
  apply range_of_fin
  decide +kernel

private theorem fits38 (r : Fin 111) : pred38 r.val :=
  (show RangeHolds pred38 0 111 from (range_join (range_join (range_join c38_0 c38_12) (range_join c38_24 (range_join c38_36 c38_48))) (range_join (range_join c38_60 c38_72) (range_join c38_84 (range_join c38_96 c38_108))))) r.val (Nat.zero_le _) r.isLt

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 0 (X x))
    (j : Fin 480) (hj : 304≤j.val) (hu : j.val<415) : CellBound Pass99.W1.table 0 x j := by
  have ha : (Pass99.W1.table.a:ℝ)=siftExponent 0 := by norm_num [Pass99.W1.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^38≤X x := le_trans (by norm_num [windowStart] : (10:ℝ)^38≤windowStart) hi.1
  have hhigh : X x≤(10:ℝ)^40 := hi.2
  exact segment Pass99.W1.certified ha hx hi hlow hhigh hj hu (fun r => params38 r.val) fits38

end Subcubic.Pass101.W1
