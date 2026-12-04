import Pass68Integration
import Pass68Nodes
import Pass68Tiles
import Pass68Rows

namespace TwinBrunSieve.Certificate68
open Set
open Certificate43 Certificate53 Certificate54 Certificate56 Certificate67

theorem centeredEnergy_on_last_gap {l : ℝ} (hl : 1/2 < l) (hu : l < 143/100) :
    centeredEnergy l ≤ l+8988/10000 := by
  let i := ⌊200*l-100⌋₊
  have h0 : 0 ≤ 200*l-100 := by linarith
  have hiL : (i:ℝ) ≤ 200*l-100 := Nat.floor_le h0
  have hiU : 200*l-100 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hiR : (i:ℝ) < 186 := by linarith
  have hi : i < 186 := by exact_mod_cast hiR
  apply energy_of_row hi (length_mem.mpr ⟨by linarith,by linarith⟩)
    (fun j hj => allNodes (by omega)) (fun k hk => allTiles hk) (allRows hi)

/-- The actual Vaaler majorant satisfies its uniform energy bound for all nonnegative lengths. -/
theorem global_energy_08988 : ActualMajorantEnergyBound (8988/10000) :=
  actualEnergyBound_iff_single_gap.mpr (fun _ hl => centeredEnergy_on_last_gap hl.1 hl.2)

theorem interval_majorants_08988 : IntervalFourierMajorants (8988/10000) :=
  intervalFourierMajorants_of_actual_energy global_energy_08988

end TwinBrunSieve.Certificate68


