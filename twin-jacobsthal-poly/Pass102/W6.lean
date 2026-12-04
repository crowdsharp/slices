import Pass102.Window
import Pass99.W6

namespace Subcubic.Pass102.W6
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb230x110 (_ : ℕ) : Spec :=
  ⟨0,0,(2533/1000),247/1000⟩

private def testb230x110 (j : ℕ) : Prop := Fits Pass99.W6.table j (110*23025/10000) (222*23026/10000) (pickb230x110 j)
private instance (j : ℕ) : Decidable (testb230x110 j) := by unfold testb230x110; infer_instance

private theorem b230x110c230 : Pass101.RangeHolds testb230x110 230 231 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b230x110 : Pass101.RangeHolds testb230x110 230 231 :=
  b230x110c230

private def pickb230x222 (_ : ℕ) : Spec :=
  ⟨1,1,(2533/1000),247/1000⟩

private def testb230x222 (j : ℕ) : Prop := Fits Pass99.W6.table j (222*23025/10000) (260*23026/10000) (pickb230x222 j)
private instance (j : ℕ) : Decidable (testb230x222 j) := by unfold testb230x222; infer_instance

private theorem b230x222c230 : Pass101.RangeHolds testb230x222 230 231 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b230x222 : Pass101.RangeHolds testb230x222 230 231 :=
  b230x222c230

private theorem cells230 {x : ℝ} (hx : 1≤x) (hi : inWindow 5 (X x)) (j : Fin 480)
    (h₁ : 230≤j.val) (h₂ : j.val<231) : CellBound Pass99.W6.table 5 x j := by
  have ha : (Pass99.W6.table.a:ℝ)=siftExponent 5 := by norm_num [Pass99.W6.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^110≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^260 := hi.2
  by_cases h222 : X x≤(10:ℝ)^222
  · exact window_cell (lo := 110) (up := 222) (v := pickb230x110 j.val) (j := j) Pass99.W6.certified ha hx hi hlow (Or.inl h222) (b230x110 j.val h₁ h₂)
  exact window_cell (lo := 222) (up := 260) (v := pickb230x222 j.val) (j := j) Pass99.W6.certified ha hx hi (le_of_not_ge h222) (Or.inl hhigh) (b230x222 j.val h₁ h₂)
private def pickb232x110 (_ : ℕ) : Spec :=
  ⟨0,0,(2533/1000),247/1000⟩

private def testb232x110 (j : ℕ) : Prop := Fits Pass99.W6.table j (110*23025/10000) (260*23026/10000) (pickb232x110 j)
private instance (j : ℕ) : Decidable (testb232x110 j) := by unfold testb232x110; infer_instance

private theorem b232x110c232 : Pass101.RangeHolds testb232x110 232 233 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x110 : Pass101.RangeHolds testb232x110 232 233 :=
  b232x110c232

private theorem cells232 {x : ℝ} (hx : 1≤x) (hi : inWindow 5 (X x)) (j : Fin 480)
    (h₁ : 232≤j.val) (h₂ : j.val<233) : CellBound Pass99.W6.table 5 x j := by
  have ha : (Pass99.W6.table.a:ℝ)=siftExponent 5 := by norm_num [Pass99.W6.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^110≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^260 := hi.2
  exact window_cell (lo := 110) (up := 260) (v := pickb232x110 j.val) (j := j) Pass99.W6.certified ha hx hi hlow (Or.inl hhigh) (b232x110 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (230≤j ∧ j<231) ∨ (232≤j ∧ j<233)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 5 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W6.table 5 x j := by
  rcases h with h | h
  · exact cells230 hx hi j h.1 h.2
  · exact cells232 hx hi j h.1 h.2

end Subcubic.Pass102.W6
