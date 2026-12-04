import Pass102.Window
import Pass99.W5

namespace Subcubic.Pass102.W5
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb211x57 (j : ℕ) : Spec :=
  if j<212 then ⟨1,2,(2533/1000),247/1000⟩ else
  if j<214 then ⟨0,2,(2533/1000),247/1000⟩ else
  if j<221 then ⟨0,1,(2533/1000),247/1000⟩ else
  ⟨0,0,(2533/1000),247/1000⟩

private def testb211x57 (j : ℕ) : Prop := Fits Pass99.W5.table j (57*23025/10000) (83*23026/10000) (pickb211x57 j)
private instance (j : ℕ) : Decidable (testb211x57 j) := by unfold testb211x57; infer_instance

private theorem b211x57c211 : Pass101.RangeHolds testb211x57 211 219 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x57c219 : Pass101.RangeHolds testb211x57 219 227 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x57c227 : Pass101.RangeHolds testb211x57 227 229 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x57 : Pass101.RangeHolds testb211x57 211 229 :=
  (Pass101.range_join b211x57c211 (Pass101.range_join b211x57c219 b211x57c227))

private def pickb211x83 (j : ℕ) : Spec :=
  if j<212 then ⟨2,3,(2533/1000),247/1000⟩ else
  if j<214 then ⟨1,3,(2533/1000),247/1000⟩ else
  if j<215 then ⟨1,2,(2533/1000),247/1000⟩ else
  if j<218 then ⟨0,2,(2533/1000),247/1000⟩ else
  if j<223 then ⟨0,1,(2533/1000),247/1000⟩ else
  ⟨0,0,(2533/1000),247/1000⟩

private def testb211x83 (j : ℕ) : Prop := Fits Pass99.W5.table j (83*23025/10000) (96*23026/10000) (pickb211x83 j)
private instance (j : ℕ) : Decidable (testb211x83 j) := by unfold testb211x83; infer_instance

private theorem b211x83c211 : Pass101.RangeHolds testb211x83 211 219 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x83c219 : Pass101.RangeHolds testb211x83 219 227 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x83c227 : Pass101.RangeHolds testb211x83 227 229 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x83 : Pass101.RangeHolds testb211x83 211 229 :=
  (Pass101.range_join b211x83c211 (Pass101.range_join b211x83c219 b211x83c227))

private def pickb211x96 (j : ℕ) : Spec :=
  if j<212 then ⟨2,4,(2533/1000),247/1000⟩ else
  if j<215 then ⟨2,3,(2533/1000),247/1000⟩ else
  if j<216 then ⟨1,3,(2533/1000),247/1000⟩ else
  if j<218 then ⟨1,2,(2533/1000),247/1000⟩ else
  if j<220 then ⟨0,2,(2533/1000),247/1000⟩ else
  if j<224 then ⟨0,1,(2533/1000),247/1000⟩ else
  ⟨0,0,(2533/1000),247/1000⟩

private def testb211x96 (j : ℕ) : Prop := Fits Pass99.W5.table j (96*23025/10000) (110*23026/10000) (pickb211x96 j)
private instance (j : ℕ) : Decidable (testb211x96 j) := by unfold testb211x96; infer_instance

private theorem b211x96c211 : Pass101.RangeHolds testb211x96 211 219 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x96c219 : Pass101.RangeHolds testb211x96 219 227 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x96c227 : Pass101.RangeHolds testb211x96 227 229 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b211x96 : Pass101.RangeHolds testb211x96 211 229 :=
  (Pass101.range_join b211x96c211 (Pass101.range_join b211x96c219 b211x96c227))

private theorem cells211 {x : ℝ} (hx : 1≤x) (hi : inWindow 4 (X x)) (j : Fin 480)
    (h₁ : 211≤j.val) (h₂ : j.val<229) : CellBound Pass99.W5.table 4 x j := by
  have ha : (Pass99.W5.table.a:ℝ)=siftExponent 4 := by norm_num [Pass99.W5.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^57≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^110 := hi.2
  by_cases h83 : X x≤(10:ℝ)^83
  · exact window_cell (lo := 57) (up := 83) (v := pickb211x57 j.val) (j := j) Pass99.W5.certified ha hx hi hlow (Or.inl h83) (b211x57 j.val h₁ h₂)
  by_cases h96 : X x≤(10:ℝ)^96
  · exact window_cell (lo := 83) (up := 96) (v := pickb211x83 j.val) (j := j) Pass99.W5.certified ha hx hi (le_of_not_ge h83) (Or.inl h96) (b211x83 j.val h₁ h₂)
  exact window_cell (lo := 96) (up := 110) (v := pickb211x96 j.val) (j := j) Pass99.W5.certified ha hx hi (le_of_not_ge h96) (Or.inl hhigh) (b211x96 j.val h₁ h₂)
private def pickb433x57 (j : ℕ) : Spec :=
  if j<436 then ⟨0,0,(249/100),3/10⟩ else
  ⟨0,0,(117/50),3/10⟩

private def testb433x57 (j : ℕ) : Prop := Fits Pass99.W5.table j (57*23025/10000) (110*23026/10000) (pickb433x57 j)
private instance (j : ℕ) : Decidable (testb433x57 j) := by unfold testb433x57; infer_instance

private theorem b433x57c433 : Pass101.RangeHolds testb433x57 433 441 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b433x57c441 : Pass101.RangeHolds testb433x57 441 449 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b433x57 : Pass101.RangeHolds testb433x57 433 449 :=
  (Pass101.range_join b433x57c433 b433x57c441)

private theorem cells433 {x : ℝ} (hx : 1≤x) (hi : inWindow 4 (X x)) (j : Fin 480)
    (h₁ : 433≤j.val) (h₂ : j.val<449) : CellBound Pass99.W5.table 4 x j := by
  have ha : (Pass99.W5.table.a:ℝ)=siftExponent 4 := by norm_num [Pass99.W5.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^57≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^110 := hi.2
  exact window_cell (lo := 57) (up := 110) (v := pickb433x57 j.val) (j := j) Pass99.W5.certified ha hx hi hlow (Or.inl hhigh) (b433x57 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (211≤j ∧ j<229) ∨ (433≤j ∧ j<449)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 4 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W5.table 4 x j := by
  rcases h with h | h
  · exact cells211 hx hi j h.1 h.2
  · exact cells433 hx hi j h.1 h.2

end Subcubic.Pass102.W5
