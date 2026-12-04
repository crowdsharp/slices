import Pass102.Window
import Pass99.W1

namespace Subcubic.Pass102.W1
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb139x38 (j : ℕ) : Spec :=
  if j<141 then ⟨2,7,(249/100),3/10⟩ else
  if j<151 then ⟨2,6,(249/100),3/10⟩ else
  if j<157 then ⟨2,5,(249/100),3/10⟩ else
  if j<162 then ⟨1,5,(249/100),3/10⟩ else
  if j<169 then ⟨1,4,(249/100),3/10⟩ else
  if j<172 then ⟨0,4,(249/100),3/10⟩ else
  if j<183 then ⟨0,3,(249/100),3/10⟩ else
  if j<194 then ⟨0,2,(249/100),3/10⟩ else
  if j<204 then ⟨0,1,(249/100),3/10⟩ else
  ⟨0,0,(249/100),3/10⟩

private def testb139x38 (j : ℕ) : Prop := Fits Pass99.W1.table j (38*23025/10000) (40*23026/10000) (pickb139x38 j)
private instance (j : ℕ) : Decidable (testb139x38 j) := by unfold testb139x38; infer_instance

private theorem b139x38c139 : Pass101.RangeHolds testb139x38 139 147 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c147 : Pass101.RangeHolds testb139x38 147 155 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c155 : Pass101.RangeHolds testb139x38 155 163 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c163 : Pass101.RangeHolds testb139x38 163 171 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c171 : Pass101.RangeHolds testb139x38 171 179 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c179 : Pass101.RangeHolds testb139x38 179 187 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c187 : Pass101.RangeHolds testb139x38 187 195 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c195 : Pass101.RangeHolds testb139x38 195 203 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c203 : Pass101.RangeHolds testb139x38 203 211 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38c211 : Pass101.RangeHolds testb139x38 211 216 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b139x38 : Pass101.RangeHolds testb139x38 139 216 :=
  (Pass101.range_join (Pass101.range_join (Pass101.range_join b139x38c139 b139x38c147) (Pass101.range_join b139x38c155 (Pass101.range_join b139x38c163 b139x38c171))) (Pass101.range_join (Pass101.range_join b139x38c179 b139x38c187) (Pass101.range_join b139x38c195 (Pass101.range_join b139x38c203 b139x38c211))))

private theorem cells139 {x : ℝ} (hx : 1≤x) (hi : inWindow 0 (X x)) (j : Fin 480)
    (h₁ : 139≤j.val) (h₂ : j.val<216) : CellBound Pass99.W1.table 0 x j := by
  have ha : (Pass99.W1.table.a:ℝ)=siftExponent 0 := by norm_num [Pass99.W1.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^38≤X x := le_trans (by norm_num [windowStart] : (10:ℝ)^38≤windowStart) hi.1
  have hhigh : X x≤(10:ℝ)^40 := hi.2
  exact window_cell (lo := 38) (up := 40) (v := pickb139x38 j.val) (j := j) Pass99.W1.certified ha hx hi hlow (Or.inl hhigh) (b139x38 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (139≤j ∧ j<216)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 0 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W1.table 0 x j := by
  exact cells139 hx hi j h.1 h.2

end Subcubic.Pass102.W1
