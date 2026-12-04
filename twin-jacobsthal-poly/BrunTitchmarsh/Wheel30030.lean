import BrunTitchmarsh.WheelErrorScan

/-! Complete kernel-checked wheel-30030 discrepancy certificate. -/
namespace BrunTitchmarsh

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem mass_30030 : mass 30030 = 5760 := by
  rw [mass_eq_totient]
  have h : Nat.totient 30030 = 5760 := by decide +kernel
  norm_num [h]

theorem wheel30030_scan : wheelErrorScan 30030 5760 (-100770) 106530 30030 0 0 = true := by
  decide +kernel

theorem residues_30030 : ∀ r : Fin 30030,
    -100770 ≤ scaledError 30030 r ∧ scaledError 30030 r ≤ 106530 :=
  wheelErrorScan_residues mass_30030 wheel30030_scan

theorem density_30030 : density 30030 = (192 : ℝ) / 1001 := by
  norm_num [density, mass_30030]

theorem realError_30030_bounds {X : ℝ} (hX : 0 ≤ X) :
    -(3551 : ℝ) / 1001 < realError 30030 X ∧ realError 30030 X ≤ 3551 / 1001 := by
  have h := realError_bounds (by norm_num : 0 < 30030)
    (by rw [mass_30030]; norm_num) residues_30030 hX
  norm_num [mass_30030] at h ⊢
  exact h

theorem interval_discrepancy_30030 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |intervalError 30030 α β| < (7102 : ℝ) / 1001 := by
  have h := intervalError_abs_lt (by norm_num : 0 < 30030)
    (by rw [mass_30030]; norm_num) residues_30030 hα hβ
  norm_num [mass_30030] at h ⊢
  exact h

end BrunTitchmarsh
