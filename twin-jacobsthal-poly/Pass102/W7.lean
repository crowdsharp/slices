import Pass102.Window
import Pass99.W7

namespace Subcubic.Pass102.W7
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb232x260 (_ : ℕ) : Spec :=
  ⟨0,0,(2533/1000),247/1000⟩

private def testb232x260 (j : ℕ) : Prop := Fits Pass99.W7.table j (260*23025/10000) (750*23026/10000) (pickb232x260 j)
private instance (j : ℕ) : Decidable (testb232x260 j) := by unfold testb232x260; infer_instance

private theorem b232x260c232 : Pass101.RangeHolds testb232x260 232 233 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x260 : Pass101.RangeHolds testb232x260 232 233 :=
  b232x260c232

private theorem cells232 {x : ℝ} (hx : 1≤x) (hi : inWindow 6 (X x)) (j : Fin 480)
    (h₁ : 232≤j.val) (h₂ : j.val<233) : CellBound Pass99.W7.table 6 x j := by
  have ha : (Pass99.W7.table.a:ℝ)=siftExponent 6 := by norm_num [Pass99.W7.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^260≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^750 := hi.2
  exact window_cell (lo := 260) (up := 750) (v := pickb232x260 j.val) (j := j) Pass99.W7.certified ha hx hi hlow (Or.inl hhigh) (b232x260 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (232≤j ∧ j<233)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 6 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W7.table 6 x j := by
  exact cells232 hx hi j h.1 h.2

end Subcubic.Pass102.W7
