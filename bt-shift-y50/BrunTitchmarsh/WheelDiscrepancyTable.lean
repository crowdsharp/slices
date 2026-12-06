import BrunTitchmarsh.WheelDiscrepancyOptimality
import BrunTitchmarsh.Wheel210
import BrunTitchmarsh.Wheel30030

/-! Generated witnesses for the manuscript discrepancy table.
Each finite scan and extremum is kernel checked, then attached to the general definitions. -/
set_option Elab.async false
namespace BrunTitchmarsh
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem discrepancyTable_2_certificate :
    mass 2 = 1 ∧
    wheelErrorScan 2 1 (0) 1 2 0 0 = true ∧
    scaledError 2 1 = 1 := by decide +kernel

theorem maxScaledPrefix_2 : maxScaledPrefix 2 = 1 := by
  have hc := wheelErrorScan_residues discrepancyTable_2_certificate.1 discrepancyTable_2_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_2_certificate.2.2

theorem discrepancyTable_2 :
    density 2 = (1 / 2 : ℝ) ∧
    wheelRhoOne 2 = (1 / 2 : ℝ) ∧
    wheelRhoReal 2 = (1 / 1 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_2_certificate.1, maxScaledPrefix_2]

theorem discrepancyTable_6_certificate :
    mass 6 = 2 ∧
    wheelErrorScan 6 2 (-2) 4 6 0 0 = true ∧
    scaledError 6 1 = 4 := by decide +kernel

theorem maxScaledPrefix_6 : maxScaledPrefix 6 = 4 := by
  have hc := wheelErrorScan_residues discrepancyTable_6_certificate.1 discrepancyTable_6_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_6_certificate.2.2

theorem discrepancyTable_6 :
    density 6 = (1 / 3 : ℝ) ∧
    wheelRhoOne 6 = (1 / 1 : ℝ) ∧
    wheelRhoReal 6 = (4 / 3 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_6_certificate.1, maxScaledPrefix_6]

theorem discrepancyTable_14_certificate :
    mass 14 = 6 ∧
    wheelErrorScan 14 6 (-6) 12 14 0 0 = true ∧
    scaledError 14 5 = 12 := by decide +kernel

theorem maxScaledPrefix_14 : maxScaledPrefix 14 = 12 := by
  have hc := wheelErrorScan_residues discrepancyTable_14_certificate.1 discrepancyTable_14_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_14_certificate.2.2

theorem discrepancyTable_14 :
    density 14 = (3 / 7 : ℝ) ∧
    wheelRhoOne 14 = (9 / 7 : ℝ) ∧
    wheelRhoReal 14 = (12 / 7 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_14_certificate.1, maxScaledPrefix_14]

theorem discrepancyTable_30_certificate :
    mass 30 = 8 ∧
    wheelErrorScan 30 8 (-20) 28 30 0 0 = true ∧
    scaledError 30 19 = 28 := by decide +kernel

theorem maxScaledPrefix_30 : maxScaledPrefix 30 = 28 := by
  have hc := wheelErrorScan_residues discrepancyTable_30_certificate.1 discrepancyTable_30_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_30_certificate.2.2

theorem discrepancyTable_30 :
    density 30 = (4 / 15 : ℝ) ∧
    wheelRhoOne 30 = (8 / 5 : ℝ) ∧
    wheelRhoReal 30 = (28 / 15 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_30_certificate.1, maxScaledPrefix_30]

theorem discrepancyTable_35_certificate :
    mass 35 = 24 ∧
    wheelErrorScan 35 24 (-20) 44 35 0 0 = true ∧
    scaledError 35 4 = 44 := by decide +kernel

theorem maxScaledPrefix_35 : maxScaledPrefix 35 = 44 := by
  have hc := wheelErrorScan_residues discrepancyTable_35_certificate.1 discrepancyTable_35_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_35_certificate.2.2

theorem discrepancyTable_35 :
    density 35 = (24 / 35 : ℝ) ∧
    wheelRhoOne 35 = (64 / 35 : ℝ) ∧
    wheelRhoReal 35 = (88 / 35 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_35_certificate.1, maxScaledPrefix_35]

theorem discrepancyTable_42_certificate :
    mass 42 = 12 ∧
    wheelErrorScan 42 12 (-36) 48 42 0 0 = true ∧
    scaledError 42 31 = 48 := by decide +kernel

theorem maxScaledPrefix_42 : maxScaledPrefix 42 = 48 := by
  have hc := wheelErrorScan_residues discrepancyTable_42_certificate.1 discrepancyTable_42_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_42_certificate.2.2

theorem discrepancyTable_42 :
    density 42 = (2 / 7 : ℝ) ∧
    wheelRhoOne 42 = (2 / 1 : ℝ) ∧
    wheelRhoReal 42 = (16 / 7 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_42_certificate.1, maxScaledPrefix_42]

theorem discrepancyTable_70_certificate :
    mass 70 = 24 ∧
    wheelErrorScan 70 24 (-64) 88 70 0 0 = true ∧
    scaledError 70 43 = 88 := by decide +kernel

theorem maxScaledPrefix_70 : maxScaledPrefix 70 = 88 := by
  have hc := wheelErrorScan_residues discrepancyTable_70_certificate.1 discrepancyTable_70_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_70_certificate.2.2

theorem discrepancyTable_70 :
    density 70 = (12 / 35 : ℝ) ∧
    wheelRhoOne 70 = (76 / 35 : ℝ) ∧
    wheelRhoReal 70 = (88 / 35 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_70_certificate.1, maxScaledPrefix_70]

theorem maxScaledPrefix_210 : maxScaledPrefix 210 = 318 := by
  have hc := residues_210
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) upper_extremum_210

theorem discrepancyTable_210 :
    density 210 = (8 / 35 : ℝ) ∧
    wheelRhoOne 210 = (14 / 5 : ℝ) ∧
    wheelRhoReal 210 = (106 / 35 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, mass_210, maxScaledPrefix_210]

theorem discrepancyTable_2310_certificate :
    mass 2310 = 480 ∧
    wheelErrorScan 2310 480 (-5340) 5820 2310 0 0 = true ∧
    scaledError 2310 113 = 5820 := by decide +kernel

theorem maxScaledPrefix_2310 : maxScaledPrefix 2310 = 5820 := by
  have hc := wheelErrorScan_residues discrepancyTable_2310_certificate.1 discrepancyTable_2310_certificate.2.1
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_2310_certificate.2.2

theorem discrepancyTable_2310 :
    density 2310 = (16 / 77 : ℝ) ∧
    wheelRhoOne 2310 = (372 / 77 : ℝ) ∧
    wheelRhoReal 2310 = (388 / 77 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, discrepancyTable_2310_certificate.1, maxScaledPrefix_2310]

theorem discrepancyTable_30030_peak : scaledError 30030 11029 = 106530 := by decide +kernel

theorem maxScaledPrefix_30030 : maxScaledPrefix 30030 = 106530 := by
  have hc := residues_30030
  exact maxScaledPrefix_of_certificate (fun r => (hc r).2) (by norm_num) discrepancyTable_30030_peak

theorem discrepancyTable_30030 :
    density 30030 = (192 / 1001 : ℝ) ∧
    wheelRhoOne 30030 = (6910 / 1001 : ℝ) ∧
    wheelRhoReal 30030 = (7102 / 1001 : ℝ) := by
  rw [wheelRhoOne_eq (by norm_num), wheelRhoReal_eq (by norm_num)]
  norm_num [density, mass_30030, maxScaledPrefix_30030]

theorem discrepancyTable_one :
    density 1 = 1 ∧ wheelRhoOne 1 = 0 ∧ wheelRhoReal 1 = 1 := by
  norm_num [density, mass, prefixCount, unitIndicator, wheelRhoReal, wheelRhoOne,
    maxScaledBlockError, scaledBlockError, block, Finset.range_add_one]

end BrunTitchmarsh
