import Pass102.Window
import Pass99.W2

namespace Subcubic.Pass102.W2
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb153x40 (j : ℕ) : Spec :=
  if j<160 then ⟨2,6,(249/100),3/10⟩ else
  if j<167 then ⟨2,5,(249/100),3/10⟩ else
  if j<170 then ⟨1,5,(249/100),3/10⟩ else
  if j<178 then ⟨1,4,(249/100),3/10⟩ else
  if j<180 then ⟨0,4,(249/100),3/10⟩ else
  if j<190 then ⟨0,3,(249/100),3/10⟩ else
  if j<201 then ⟨0,2,(249/100),3/10⟩ else
  if j<211 then ⟨0,1,(249/100),3/10⟩ else
  ⟨0,0,(249/100),3/10⟩

private def testb153x40 (j : ℕ) : Prop := Fits Pass99.W2.table j (40*23025/10000) (42*23026/10000) (pickb153x40 j)
private instance (j : ℕ) : Decidable (testb153x40 j) := by unfold testb153x40; infer_instance

private theorem b153x40c153 : Pass101.RangeHolds testb153x40 153 161 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c161 : Pass101.RangeHolds testb153x40 161 169 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c169 : Pass101.RangeHolds testb153x40 169 177 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c177 : Pass101.RangeHolds testb153x40 177 185 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c185 : Pass101.RangeHolds testb153x40 185 193 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c193 : Pass101.RangeHolds testb153x40 193 201 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c201 : Pass101.RangeHolds testb153x40 201 209 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c209 : Pass101.RangeHolds testb153x40 209 217 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40c217 : Pass101.RangeHolds testb153x40 217 222 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x40 : Pass101.RangeHolds testb153x40 153 222 :=
  (Pass101.range_join (Pass101.range_join (Pass101.range_join b153x40c153 b153x40c161) (Pass101.range_join b153x40c169 b153x40c177)) (Pass101.range_join (Pass101.range_join b153x40c185 b153x40c193) (Pass101.range_join b153x40c201 (Pass101.range_join b153x40c209 b153x40c217))))

private def pickb153x42 (j : ℕ) : Spec :=
  if j<154 then ⟨2,7,(249/100),3/10⟩ else
  if j<163 then ⟨2,6,(249/100),3/10⟩ else
  if j<169 then ⟨2,5,(249/100),3/10⟩ else
  if j<173 then ⟨1,5,(249/100),3/10⟩ else
  if j<180 then ⟨1,4,(249/100),3/10⟩ else
  if j<182 then ⟨0,4,(249/100),3/10⟩ else
  if j<192 then ⟨0,3,(249/100),3/10⟩ else
  if j<201 then ⟨0,2,(249/100),3/10⟩ else
  if j<211 then ⟨0,1,(249/100),3/10⟩ else
  ⟨0,0,(249/100),3/10⟩

private def testb153x42 (j : ℕ) : Prop := Fits Pass99.W2.table j (42*23025/10000) (43*23026/10000) (pickb153x42 j)
private instance (j : ℕ) : Decidable (testb153x42 j) := by unfold testb153x42; infer_instance

private theorem b153x42c153 : Pass101.RangeHolds testb153x42 153 161 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c161 : Pass101.RangeHolds testb153x42 161 169 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c169 : Pass101.RangeHolds testb153x42 169 177 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c177 : Pass101.RangeHolds testb153x42 177 185 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c185 : Pass101.RangeHolds testb153x42 185 193 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c193 : Pass101.RangeHolds testb153x42 193 201 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c201 : Pass101.RangeHolds testb153x42 201 209 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c209 : Pass101.RangeHolds testb153x42 209 217 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42c217 : Pass101.RangeHolds testb153x42 217 222 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b153x42 : Pass101.RangeHolds testb153x42 153 222 :=
  (Pass101.range_join (Pass101.range_join (Pass101.range_join b153x42c153 b153x42c161) (Pass101.range_join b153x42c169 b153x42c177)) (Pass101.range_join (Pass101.range_join b153x42c185 b153x42c193) (Pass101.range_join b153x42c201 (Pass101.range_join b153x42c209 b153x42c217))))

private theorem cells153 {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x)) (j : Fin 480)
    (h₁ : 153≤j.val) (h₂ : j.val<222) : CellBound Pass99.W2.table 1 x j := by
  have ha : (Pass99.W2.table.a:ℝ)=siftExponent 1 := by norm_num [Pass99.W2.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^40≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^43 := hi.2
  by_cases h42 : X x≤(10:ℝ)^42
  · exact window_cell (lo := 40) (up := 42) (v := pickb153x40 j.val) (j := j) Pass99.W2.certified ha hx hi hlow (Or.inl h42) (b153x40 j.val h₁ h₂)
  exact window_cell (lo := 42) (up := 43) (v := pickb153x42 j.val) (j := j) Pass99.W2.certified ha hx hi (le_of_not_ge h42) (Or.inl hhigh) (b153x42 j.val h₁ h₂)
private def pickb317x40 (_ : ℕ) : Spec :=
  ⟨0,0,(249/100),3/10⟩

private def testb317x40 (j : ℕ) : Prop := Fits Pass99.W2.table j (40*23025/10000) (43*23026/10000) (pickb317x40 j)
private instance (j : ℕ) : Decidable (testb317x40 j) := by unfold testb317x40; infer_instance

private theorem b317x40c317 : Pass101.RangeHolds testb317x40 317 319 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b317x40 : Pass101.RangeHolds testb317x40 317 319 :=
  b317x40c317

private theorem cells317 {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x)) (j : Fin 480)
    (h₁ : 317≤j.val) (h₂ : j.val<319) : CellBound Pass99.W2.table 1 x j := by
  have ha : (Pass99.W2.table.a:ℝ)=siftExponent 1 := by norm_num [Pass99.W2.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^40≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^43 := hi.2
  exact window_cell (lo := 40) (up := 43) (v := pickb317x40 j.val) (j := j) Pass99.W2.certified ha hx hi hlow (Or.inl hhigh) (b317x40 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (153≤j ∧ j<222) ∨ (317≤j ∧ j<319)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 1 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W2.table 1 x j := by
  rcases h with h | h
  · exact cells153 hx hi j h.1 h.2
  · exact cells317 hx hi j h.1 h.2

end Subcubic.Pass102.W2
