import Pass102.Window
import Pass99.W3

namespace Subcubic.Pass102.W3
open Pass95 Pass96 Pass99 Oppermann
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def pickb174x43 (j : ℕ) : Spec :=
  if j<176 then ⟨2,6,(249/100),3/10⟩ else
  if j<185 then ⟨2,5,(249/100),3/10⟩ else
  if j<188 then ⟨2,4,(249/100),3/10⟩ else
  if j<195 then ⟨1,4,(249/100),3/10⟩ else
  if j<197 then ⟨1,3,(249/100),3/10⟩ else
  if j<204 then ⟨0,3,(249/100),3/10⟩ else
  if j<213 then ⟨0,2,(249/100),3/10⟩ else
  if j<222 then ⟨0,1,(249/100),3/10⟩ else
  ⟨0,0,(249/100),3/10⟩

private def testb174x43 (j : ℕ) : Prop := Fits Pass99.W3.table j (43*23025/10000) (48*23026/10000) (pickb174x43 j)
private instance (j : ℕ) : Decidable (testb174x43 j) := by unfold testb174x43; infer_instance

private theorem b174x43c174 : Pass101.RangeHolds testb174x43 174 182 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c182 : Pass101.RangeHolds testb174x43 182 190 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c190 : Pass101.RangeHolds testb174x43 190 198 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c198 : Pass101.RangeHolds testb174x43 198 206 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c206 : Pass101.RangeHolds testb174x43 206 214 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c214 : Pass101.RangeHolds testb174x43 214 222 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c222 : Pass101.RangeHolds testb174x43 222 230 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43c230 : Pass101.RangeHolds testb174x43 230 233 := by
  apply Pass101.range_of_fin
  decide +kernel

private theorem b174x43 : Pass101.RangeHolds testb174x43 174 233 :=
  (Pass101.range_join (Pass101.range_join (Pass101.range_join b174x43c174 b174x43c182) (Pass101.range_join b174x43c190 b174x43c198)) (Pass101.range_join (Pass101.range_join b174x43c206 b174x43c214) (Pass101.range_join b174x43c222 b174x43c230)))

private theorem cells174 {x : ℝ} (hx : 1≤x) (hi : inWindow 2 (X x)) (j : Fin 480)
    (h₁ : 174≤j.val) (h₂ : j.val<233) : CellBound Pass99.W3.table 2 x j := by
  have ha : (Pass99.W3.table.a:ℝ)=siftExponent 2 := by norm_num [Pass99.W3.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^43≤X x := hi.1
  have hhigh : X x≤(10:ℝ)^48 := hi.2
  exact window_cell (lo := 43) (up := 48) (v := pickb174x43 j.val) (j := j) Pass99.W3.certified ha hx hi hlow (Or.inl hhigh) (b174x43 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (174≤j ∧ j<233)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hx : 1≤x) (hi : inWindow 2 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W3.table 2 x j := by
  exact cells174 hx hi j h.1 h.2

end Subcubic.Pass102.W3
