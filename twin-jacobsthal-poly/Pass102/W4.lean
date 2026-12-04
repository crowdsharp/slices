import Pass102.Window
import Pass99.W4

namespace Subcubic.Pass102.W4
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb192x48 (j : ℕ) : Spec :=
  if j<193 then ⟨2,5,(249/100),3/10⟩ else
  if j<200 then ⟨2,4,(249/100),3/10⟩ else
  if j<201 then ⟨1,4,(249/100),3/10⟩ else
  if j<202 then ⟨2,3,(249/100),3/10⟩ else
  if j<208 then ⟨1,3,(249/100),3/10⟩ else
  if j<209 then ⟨0,3,(249/100),3/10⟩ else
  if j<210 then ⟨1,2,(249/100),3/10⟩ else
  if j<217 then ⟨0,2,(249/100),3/10⟩ else
  if j<226 then ⟨0,1,(249/100),3/10⟩ else
  ⟨0,0,(249/100),3/10⟩

private def testb192x48 (j : ℕ) : Prop := Fits Pass99.W4.table j (48*23025/10000) (54*23026/10000) (pickb192x48 j)
private instance (j : ℕ) : Decidable (testb192x48 j) := by unfold testb192x48; infer_instance

private theorem b192x48c192 : Pass101.RangeHolds testb192x48 192 200 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48c200 : Pass101.RangeHolds testb192x48 200 208 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48c208 : Pass101.RangeHolds testb192x48 208 216 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48c216 : Pass101.RangeHolds testb192x48 216 224 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48c224 : Pass101.RangeHolds testb192x48 224 232 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48c232 : Pass101.RangeHolds testb192x48 232 235 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x48 : Pass101.RangeHolds testb192x48 192 235 :=
  (Pass101.range_join (Pass101.range_join b192x48c192 (Pass101.range_join b192x48c200 b192x48c208)) (Pass101.range_join b192x48c216 (Pass101.range_join b192x48c224 b192x48c232)))

private def pickb192x54 (j : ℕ) : Spec :=
  if j<198 then ⟨2,5,(2533/1000),247/1000⟩ else
  if j<202 then ⟨2,4,(2533/1000),247/1000⟩ else
  if j<205 then ⟨1,4,(2533/1000),247/1000⟩ else
  if j<209 then ⟨1,3,(2533/1000),247/1000⟩ else
  if j<212 then ⟨0,3,(2533/1000),247/1000⟩ else
  if j<219 then ⟨0,2,(2533/1000),247/1000⟩ else
  if j<226 then ⟨0,1,(2533/1000),247/1000⟩ else
  ⟨0,0,(2533/1000),247/1000⟩

private def testb192x54 (j : ℕ) : Prop := Fits Pass99.W4.table j (54*23025/10000) (57*23026/10000) (pickb192x54 j)
private instance (j : ℕ) : Decidable (testb192x54 j) := by unfold testb192x54; infer_instance

private theorem b192x54c192 : Pass101.RangeHolds testb192x54 192 200 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54c200 : Pass101.RangeHolds testb192x54 200 208 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54c208 : Pass101.RangeHolds testb192x54 208 216 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54c216 : Pass101.RangeHolds testb192x54 216 224 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54c224 : Pass101.RangeHolds testb192x54 224 232 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54c232 : Pass101.RangeHolds testb192x54 232 235 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b192x54 : Pass101.RangeHolds testb192x54 192 235 :=
  (Pass101.range_join (Pass101.range_join b192x54c192 (Pass101.range_join b192x54c200 b192x54c208)) (Pass101.range_join b192x54c216 (Pass101.range_join b192x54c224 b192x54c232)))

private theorem cells192 {x : ℝ} (hx : 1≤x) (hi : inWindow 3 (X x)) (j : Fin 480)
    (h₁ : 192≤j.val) (h₂ : j.val<235) : CellBound Pass99.W4.table 3 x j := by
  have ha : (Pass99.W4.table.a:ℝ)=siftExponent 3 := by norm_num [Pass99.W4.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^48≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^57 := hi.2
  by_cases h54 : X x≤(10:ℝ)^54
  · exact window_cell (lo := 48) (up := 54) (v := pickb192x48 j.val) (j := j) Pass99.W4.certified ha hx hi hlow (Or.inl h54) (b192x48 j.val h₁ h₂)
  exact window_cell (lo := 54) (up := 57) (v := pickb192x54 j.val) (j := j) Pass99.W4.certified ha hx hi (le_of_not_ge h54) (Or.inl hhigh) (b192x54 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (192≤j ∧ j<235)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 3 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W4.table 3 x j := by
  exact cells192 hx hi j h.1 h.2

end Subcubic.Pass102.W4
