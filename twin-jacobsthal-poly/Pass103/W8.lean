import Pass103.Window
import Pass103.CertW8
namespace Subcubic.Pass103.W8
open Pass95 Pass96 Pass99 Oppermann
private theorem cells0 {x : ℝ} (hm : PartialMertensInput 100000 (7/25000)) (hx : 1≤x) (hi : inWindow 7 (X x)) (j : Fin 480)
    (h₁ : 0≤j.val) (h₂ : j.val<232) : CellBound Pass99.W8.table 7 x j := by
  have ha : (Pass99.W8.table.a:ℝ)=siftExponent 7 := by norm_num [Pass99.W8.table,siftExponent,windowTerms]
  have hlow : (10:ℝ)^750≤X x := hi
  exact window_cell (lo := 750) (up := 0) (v := pickb0x750 j.val) (j := j) Pass99.W8.certified ha hm hx hi hlow (Or.inr rfl) (b0x750 j.val h₁ h₂)

def Covered (j : ℕ) : Prop := (0≤j ∧ j<232)
instance (j : ℕ) : Decidable (Covered j) := by unfold Covered; infer_instance

theorem cells {x : ℝ} (hm : PartialMertensInput 100000 (7/25000)) (hx : 1≤x) (hi : inWindow 7 (X x)) (j : Fin 480) (h : Covered j.val) :
    CellBound Pass99.W8.table 7 x j := by
  exact cells0 hm hx hi j h.1 h.2

end Subcubic.Pass103.W8
