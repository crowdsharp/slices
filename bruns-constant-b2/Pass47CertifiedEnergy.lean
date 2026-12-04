import Pass47IntegralAssembly
import Pass47Block000
import Pass47Block001
import Pass47Block002
import Pass47Block003
import Pass47Block004
import Pass47Block005
import Pass47Block006
import Pass47Block007
import Pass47Block008
import Pass47Block009
import Pass47Block010
import Pass47Block011
import Pass47Block012
import Pass47Block013
import Pass47Block014
import Pass47Block015
import Pass47Block016
import Pass47Block017
import Pass47Block018
import Pass47Block019

namespace TwinBrunSieve.Certificate47
open Certificate46
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def fullRows : List Row := ((((b000_rows ++ b001_rows) ++ (b002_rows ++ (b003_rows ++ b004_rows))) ++ ((b005_rows ++ b006_rows) ++ (b007_rows ++ (b008_rows ++ b009_rows)))) ++ (((b010_rows ++ b011_rows) ++ (b012_rows ++ (b013_rows ++ b014_rows))) ++ ((b015_rows ++ b016_rows) ++ (b017_rows ++ (b018_rows ++ b019_rows)))))

theorem fullRows_checked : checkRows fullRows = true :=
  (checkRows_append (checkRows_append (checkRows_append (checkRows_append b000_rows_checked b001_rows_checked) (checkRows_append b002_rows_checked (checkRows_append b003_rows_checked b004_rows_checked))) (checkRows_append (checkRows_append b005_rows_checked b006_rows_checked) (checkRows_append b007_rows_checked (checkRows_append b008_rows_checked b009_rows_checked)))) (checkRows_append (checkRows_append (checkRows_append b010_rows_checked b011_rows_checked) (checkRows_append b012_rows_checked (checkRows_append b013_rows_checked b014_rows_checked))) (checkRows_append (checkRows_append b015_rows_checked b016_rows_checked) (checkRows_append b017_rows_checked (checkRows_append b018_rows_checked b019_rows_checked)))))

/-- Exact ordered coverage of every ordinary cell. -/
theorem fullRows_keys : fullRows.map Row.k = (List.range 9999).map (fun i : ℕ => (i : ℤ)+1) := by
  decide +kernel

/-- Aggregate of the same integers whose analytic cell bounds were checked. -/
theorem fullRows_sum_exact :
    (-100000000000000 : ℤ)+(fullRows.map Row.upperIntegral).sum = -2144522432660160657 := by
  decide +kernel

/-- The exact rational aggregate bounds the actual folded integral. -/
theorem full_folded_integral_le :
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      (-2144522432660160657 : ℝ)/10^18 :=
  folded_integral_le_of_checked_rows fullRows fullRows_checked fullRows_keys fullRows_sum_exact

/-- A slightly sharper cap follows from the same complete cell certificate. -/
theorem vaalerEnergyConstant_le_0898763 : vaalerEnergyConstant ≤ (898763/1000000 : ℝ) :=
  energy_le_0898763_of_integral full_folded_integral_le

end TwinBrunSieve.Certificate47
