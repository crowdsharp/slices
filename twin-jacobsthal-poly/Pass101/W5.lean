import Pass101.Segment
import Pass99.W5

namespace Subcubic.Pass101.W5
open Pass95 Pass96 Pass99 Oppermann

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def params57 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(43,10), (43,10), (42,9), (42,9), (41,8), (41,8), (40,7), (40,7), (39,6), (39,6), (39,6), (38,6), (38,6), (37,5), (37,5), (36,4), (36,4), (35,4), (35,4), (34,3), (34,3), (33,3), (33,3), (32,2), (32,2), (32,2), (31,2), (31,2), (30,2), (30,2), (29,1)]
  entries[r]?.getD (0,0)

private def pred57 (r : ℕ) : Prop :=
  Fits Pass99.W5.table (449+r) (params57 r).1
      (57*23025/10000) (72*23026/10000) (family (params57 r).2)
private instance (r : ℕ) : Decidable (pred57 r) := by unfold pred57; infer_instance

private theorem c57_0 : RangeHolds pred57 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c57_12 : RangeHolds pred57 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c57_24 : RangeHolds pred57 24 31 := by
  apply range_of_fin
  decide +kernel

private theorem fits57 (r : Fin 31) : pred57 r.val :=
  (show RangeHolds pred57 0 31 from (range_join c57_0 (range_join c57_12 c57_24))) r.val (Nat.zero_le _) r.isLt

private def params72 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(55,33), (54,30), (53,28), (53,28), (52,25), (52,25), (51,23), (51,23), (50,21), (49,19), (49,19), (48,17), (48,17), (47,16), (46,14), (46,14), (45,13), (45,13), (44,11), (43,10), (43,10), (42,9), (42,9), (41,8), (41,8), (40,7), (39,6), (39,6), (38,6), (38,6), (37,5)]
  entries[r]?.getD (0,0)

private def pred72 (r : ℕ) : Prop :=
  Fits Pass99.W5.table (449+r) (params72 r).1
      (72*23025/10000) (88*23026/10000) (family (params72 r).2)
private instance (r : ℕ) : Decidable (pred72 r) := by unfold pred72; infer_instance

private theorem c72_0 : RangeHolds pred72 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c72_12 : RangeHolds pred72 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c72_24 : RangeHolds pred72 24 31 := by
  apply range_of_fin
  decide +kernel

private theorem fits72 (r : Fin 31) : pred72 r.val :=
  (show RangeHolds pred72 0 31 from (range_join c72_0 (range_join c72_12 c72_24))) r.val (Nat.zero_le _) r.isLt

private def params88 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(67,90), (66,84), (65,77), (65,77), (64,71), (63,65), (63,65), (62,60), (61,56), (60,51), (60,51), (59,47), (58,42), (58,42), (57,40), (56,36), (55,33), (55,33), (54,30), (53,28), (53,28), (52,25), (51,23), (50,21), (50,21), (49,19), (48,17), (48,17), (47,16), (46,14), (45,13)]
  entries[r]?.getD (0,0)

private def pred88 (r : ℕ) : Prop :=
  Fits Pass99.W5.table (449+r) (params88 r).1
      (88*23025/10000) (103*23026/10000) (family (params88 r).2)
private instance (r : ℕ) : Decidable (pred88 r) := by unfold pred88; infer_instance

private theorem c88_0 : RangeHolds pred88 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c88_12 : RangeHolds pred88 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c88_24 : RangeHolds pred88 24 31 := by
  apply range_of_fin
  decide +kernel

private theorem fits88 (r : Fin 31) : pred88 r.val :=
  (show RangeHolds pred88 0 31 from (range_join c88_0 (range_join c88_12 c88_24))) r.val (Nat.zero_le _) r.isLt

private def params103 (r : ℕ) : ℕ × ℕ :=
  let entries : Array (ℕ × ℕ) := #[(78,128), (78,128), (77,128), (76,128), (75,128), (74,128), (73,128), (73,128), (72,128), (71,122), (70,114), (69,105), (68,97), (67,90), (67,90), (66,84), (65,77), (64,71), (63,65), (62,60), (62,60), (61,56), (60,51), (59,47), (58,42), (57,40), (57,40), (56,36), (55,33), (54,30), (53,28)]
  entries[r]?.getD (0,0)

private def pred103 (r : ℕ) : Prop :=
  Fits Pass99.W5.table (449+r) (params103 r).1
      (103*23025/10000) (110*23026/10000) (family (params103 r).2)
private instance (r : ℕ) : Decidable (pred103 r) := by unfold pred103; infer_instance

private theorem c103_0 : RangeHolds pred103 0 12 := by
  apply range_of_fin
  decide +kernel

private theorem c103_12 : RangeHolds pred103 12 24 := by
  apply range_of_fin
  decide +kernel

private theorem c103_24 : RangeHolds pred103 24 31 := by
  apply range_of_fin
  decide +kernel

private theorem fits103 (r : Fin 31) : pred103 r.val :=
  (show RangeHolds pred103 0 31 from (range_join c103_0 (range_join c103_12 c103_24))) r.val (Nat.zero_le _) r.isLt

theorem new_cells {x : ℝ} (hx : 1≤x) (hi : inWindow 4 (X x))
    (j : Fin 480) (hj : 449≤j.val) (hu : j.val<480) : CellBound Pass99.W5.table 4 x j := by
  have ha : (Pass99.W5.table.a:ℝ)=siftExponent 4 := by norm_num [Pass99.W5.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^57≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^110 := hi.2
  by_cases h72 : X x ≤ (10:ℝ)^72
  · exact segment Pass99.W5.certified ha hx hi hlow h72 hj hu (fun r => params57 r.val) fits57
  by_cases h88 : X x ≤ (10:ℝ)^88
  · exact segment Pass99.W5.certified ha hx hi (le_of_not_ge h72) h88 hj hu (fun r => params72 r.val) fits72
  by_cases h103 : X x ≤ (10:ℝ)^103
  · exact segment Pass99.W5.certified ha hx hi (le_of_not_ge h88) h103 hj hu (fun r => params88 r.val) fits88
  exact segment Pass99.W5.certified ha hx hi (le_of_not_ge h103) hhigh hj hu (fun r => params103 r.val) fits103

end Subcubic.Pass101.W5
