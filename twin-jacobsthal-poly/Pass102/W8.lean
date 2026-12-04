import Pass102.Window
import Pass99.W8

namespace Subcubic.Pass102.W8
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb232x750 (_ : ℕ) : Spec :=
  ⟨0,0,(2533/1000),247/1000⟩

private def testb232x750 (j : ℕ) : Prop := Fits Pass99.W8.table j (750*23025/10000) (0*23026/10000) (pickb232x750 j)
private instance (j : ℕ) : Decidable (testb232x750 j) := by unfold testb232x750; infer_instance

private theorem b232x750c232 : Pass101.RangeHolds testb232x750 232 240 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c240 : Pass101.RangeHolds testb232x750 240 248 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c248 : Pass101.RangeHolds testb232x750 248 256 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c256 : Pass101.RangeHolds testb232x750 256 264 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c264 : Pass101.RangeHolds testb232x750 264 272 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c272 : Pass101.RangeHolds testb232x750 272 280 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c280 : Pass101.RangeHolds testb232x750 280 288 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c288 : Pass101.RangeHolds testb232x750 288 296 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c296 : Pass101.RangeHolds testb232x750 296 304 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c304 : Pass101.RangeHolds testb232x750 304 312 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c312 : Pass101.RangeHolds testb232x750 312 320 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c320 : Pass101.RangeHolds testb232x750 320 328 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c328 : Pass101.RangeHolds testb232x750 328 336 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c336 : Pass101.RangeHolds testb232x750 336 344 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c344 : Pass101.RangeHolds testb232x750 344 352 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c352 : Pass101.RangeHolds testb232x750 352 360 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c360 : Pass101.RangeHolds testb232x750 360 368 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c368 : Pass101.RangeHolds testb232x750 368 376 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c376 : Pass101.RangeHolds testb232x750 376 384 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c384 : Pass101.RangeHolds testb232x750 384 392 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c392 : Pass101.RangeHolds testb232x750 392 400 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c400 : Pass101.RangeHolds testb232x750 400 408 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c408 : Pass101.RangeHolds testb232x750 408 416 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c416 : Pass101.RangeHolds testb232x750 416 424 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c424 : Pass101.RangeHolds testb232x750 424 432 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c432 : Pass101.RangeHolds testb232x750 432 440 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c440 : Pass101.RangeHolds testb232x750 440 448 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c448 : Pass101.RangeHolds testb232x750 448 456 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c456 : Pass101.RangeHolds testb232x750 456 464 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c464 : Pass101.RangeHolds testb232x750 464 472 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750c472 : Pass101.RangeHolds testb232x750 472 480 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b232x750 : Pass101.RangeHolds testb232x750 232 480 :=
  (Pass101.range_join (Pass101.range_join (Pass101.range_join (Pass101.range_join b232x750c232 (Pass101.range_join b232x750c240 b232x750c248)) (Pass101.range_join (Pass101.range_join b232x750c256 b232x750c264) (Pass101.range_join b232x750c272 b232x750c280))) (Pass101.range_join (Pass101.range_join (Pass101.range_join b232x750c288 b232x750c296) (Pass101.range_join b232x750c304 b232x750c312)) (Pass101.range_join (Pass101.range_join b232x750c320 b232x750c328) (Pass101.range_join b232x750c336 b232x750c344)))) (Pass101.range_join (Pass101.range_join (Pass101.range_join (Pass101.range_join b232x750c352 b232x750c360) (Pass101.range_join b232x750c368 b232x750c376)) (Pass101.range_join (Pass101.range_join b232x750c384 b232x750c392) (Pass101.range_join b232x750c400 b232x750c408))) (Pass101.range_join (Pass101.range_join (Pass101.range_join b232x750c416 b232x750c424) (Pass101.range_join b232x750c432 b232x750c440)) (Pass101.range_join (Pass101.range_join b232x750c448 b232x750c456) (Pass101.range_join b232x750c464 b232x750c472)))))

private theorem cells232 {x : ℝ} (hx : 1≤x) (hi : inWindow 7 (X x)) (j : Fin 480)
    (h₁ : 232≤j.val) (h₂ : j.val<480) : CellBound Pass99.W8.table 7 x j := by
  have ha : (Pass99.W8.table.a:ℝ)=siftExponent 7 := by norm_num [Pass99.W8.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^750≤X x := hi
  exact window_cell (lo := 750) (up := 0) (v := pickb232x750 j.val) (j := j) Pass99.W8.certified ha hx hi hlow (Or.inr rfl) (b232x750 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (232≤j ∧ j<480)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 7 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W8.table 7 x j := by
  exact cells232 hx hi j h.1 h.2

end Subcubic.Pass102.W8
