import Pass99.Table
import Subcubic.PrimeOneSidedVariation
import Subcubic.PrimeStepGrid

namespace Subcubic.Pass99
open Oppermann Finset

theorem reciprocal_budget {t : Table} {u : ℚ} (hc : Certified t u)
    (hm : PartialMertensInput 100000 (7/25000)) {v : ℝ}
    (hv : 1<v) (hz : 100000 ≤ v^(t.a:ℝ)) :
    (∑ j ∈ range 480, (t.w j:ℝ)*primeCellMass v t.a t.step j) ≤ (u:ℝ) := by
  let w := fun j : ℕ => (t.w j : ℝ)
  let b := gridPoint (t.a:ℝ) (t.step:ℝ)
  have ha : (0:ℝ)<t.a := Rat.cast_pos.mpr hc.a_pos
  have hδ : (0:ℝ)<t.step := Rat.cast_pos.mpr hc.step_pos
  have hw {j : ℕ} (hj : j<480) : 0 ≤ w j := Rat.cast_nonneg.mpr (hc.cells ⟨j,hj⟩).2.1
  have h := VariationAbel.prime_bins_upper_of_partial_mertens hm (by norm_num) w b 479 hv
    (le_refl (100000:ℝ)) (by norm_num)
    (fun j _ => ha.trans_le (gridPoint_start_le _ hδ.le j))
    (fun j _ => gridPoint_mono hδ.le (Nat.le_succ j))
    (fun j hj => hw (by omega)) (by simpa [b,gridPoint] using hz)
  have hp (j : ℕ) (hj : j ∈ range 480) : w j*((b (j+1)-b j)/b j) +
      (7/50000)*|w j-w (j+1)| ≤ (t.pot (j+1):ℝ)-(t.pot j:ℝ) := by
    have hq := (Rat.cast_le (K := ℝ)).mpr (hc.cells ⟨j,mem_range.mp hj⟩).2.2.2
    dsimp [Table.b] at hq
    push_cast at hq
    have hstep : b (j+1)-b j = (t.step:ℝ) := by dsimp [b,gridPoint]; push_cast; ring
    rw [hstep]; exact hq
  have ht := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun j => (t.pot j : ℝ))] at ht
  have hvar : (∑ j ∈ range 480, |w j-w (j+1)|) =
      (∑ j ∈ range 479, |w j-w (j+1)|) + w 479 := by
    rw [sum_range_succ]
    have h0 : w 480 = 0 := by dsimp [w]; rw [hc.zero]; norm_num
    rw [show 479+1=480 by decide,h0,sub_zero,abs_of_nonneg (hw (by decide))]
  rw [hvar] at ht
  have hb := (Rat.cast_le (K := ℝ)).mpr hc.budget
  push_cast at hb
  change (∑ j ∈ range 480, w j*primeCellMass v t.a t.step j) ≤ _
  change (∑ j ∈ range 480, w j*primeCellMass v t.a t.step j) ≤
    (∑ j ∈ range 480, w j*((b (j+1)-b j)/b j)) +
       ((7/25000)/2)*(w 0+w 479+∑ j ∈ range 479, |w j-w (j+1)|) at h
  change _ - _ + _*w 0 ≤ _ at hb
  linarith only [h,ht,hb]

end Subcubic.Pass99
