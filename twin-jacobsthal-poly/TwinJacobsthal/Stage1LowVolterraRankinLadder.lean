import TwinJacobsthal.Stage1LowVolterraCertificates
import TwinJacobsthal.Stage1FixedVolterra10At64BestIndex
import TwinJacobsthal.Stage1FixedVolterra20At64BestIndex
import TwinJacobsthal.Stage1FixedVolterra45At128BestIndex
import TwinJacobsthal.Stage1FixedVolterra100At128BestIndex
import TwinJacobsthal.Stage1LowRankin45
import TwinJacobsthal.Stage1LowRankin100
import TwinJacobsthal.Stage1PriorityTwoLowerMassFloor

namespace TwinJacobsthal.Stage1

open private ray_grid_indices from TwinJacobsthal.Stage1VolterraRayTable

noncomputable section

/-- Use the last certified row once the radius exceeds the table mesh. -/
def fixedReferenceBox (rows : VolterraFixedTable) (picks : Array ℕ)
    (height : ℚ) (mesh : ℕ) : VolterraBounds :=
  fun h b u =>
    let base := volterraStartingBox h b u
    let limit := min (rows.size-1) (rayGridLowerIndex mesh u)
    let index := min limit picks[limit]!
    (if height ≤ h then volterraFixedValue (rows.atIndex index).1 else base.1, base.2)

theorem fixed_reference_box_sound {rows : VolterraFixedTable} {height : ℚ} {mesh : ℕ}
    {picks : Array ℕ} (hRows : rows.Sound height mesh) (hMesh : 0 < mesh) (hSize : 0 < rows.size) :
    VolterraSound (fixedReferenceBox rows picks height mesh) := by
  intro z h u b hz hh hu hl hb
  have hBase := volterra_starting_sound hz hh hu hl hb
  refine ⟨?_, hBase.2⟩
  dsimp only [fixedReferenceBox]
  split_ifs with hRef
  · let limit := min (rows.size-1) (rayGridLowerIndex mesh u)
    let j := min limit picks[limit]!
    have hLimit : j ≤ limit := min_le_left _ _
    have hj : j < rows.size := lt_of_le_of_lt (hLimit.trans (min_le_left _ _)) (by omega)
    have hJ : (j:ℚ)/mesh ≤ u := (div_le_div_of_nonneg_right
      (by exact_mod_cast hLimit.trans (min_le_right (rows.size-1) (rayGridLowerIndex mesh u)))
      (Nat.cast_nonneg mesh)).trans (ray_grid_indices hMesh hu).1
    have hFloor := (hRows j hj hz ((Rat.cast_le.mpr hRef).trans hl)).1
    exact hFloor.trans (smooth_mass_mono z (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ z) (Rat.cast_le.mpr hJ)))
  · exact hBase.1

def rankinReferenceBox (height : ℚ) (entries : List (LowRankinTilt height)) : VolterraBounds :=
  fun h b u => (if height ≤ h then lowRankinMass entries u else 0,
    (volterraStartingBox h b u).2)

theorem rankin_reference_box_sound {height : ℚ} (entries : List (LowRankinTilt height))
    (hHeight : 0 ≤ height) : VolterraSound (rankinReferenceBox height entries) := by
  intro z h u b hz hh hu hl hb
  refine ⟨?_, (volterra_starting_sound hz hh hu hl hb).2⟩
  dsimp only [rankinReferenceBox]
  split_ifs with hRef
  · exact low_rankin_mass_sound entries hHeight (by linarith) ((Rat.cast_le.mpr hRef).trans hl)
  · simpa only [Rat.cast_zero] using (smooth_mass_raw_bounds z (z^(u:ℝ))).1

def combineLowMass (first second : VolterraBounds) : VolterraBounds :=
  fun h b u => (max (first h b u).1 (second h b u).1, (first h b u).2)

theorem combine_low_mass_sound {first second : VolterraBounds}
    (hFirst : VolterraSound first) (hSecond : VolterraSound second) :
    VolterraSound (combineLowMass first second) := by
  intro z h u b hz hh hu hl hb
  have hf := hFirst hz hh hu hl hb
  have hs := hSecond hz hh hu hl hb
  exact ⟨by simpa only [combineLowMass,Rat.cast_max] using max_le hf.1 hs.1, hf.2⟩

private theorem low_reference_cutoff {height : ℝ} (hHeight : 10 ≤ height) :
    (1009:ℝ) ≤ Real.exp height := by
  have hLog := (Subcubic.Pass110.log_bounds 1009 (by norm_num)).2
  have hUpper : Subcubic.Pass110.upperLog 1009 ≤ (10:ℚ) := by decide +kernel
  have hTen : Real.log (1009:ℝ) ≤ 10 := by
    simpa using hLog.trans (Rat.cast_le (K:=ℝ).mpr hUpper)
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 1009)]
  exact Real.exp_le_exp.mpr (hTen.trans hHeight)

private def lowRankinFloors : VolterraBounds :=
  combineLowMass
    (transportMassFloor (rankinReferenceBox 45 lowRankin45Schedule) 45)
    (transportMassFloor (rankinReferenceBox 100 lowRankin100Schedule) 100)

private theorem low_rankin_floors_sound : VolterraSound lowRankinFloors :=
  combine_low_mass_sound
    (transport_mass_floor_sound (rankin_reference_box_sound lowRankin45Schedule (by norm_num))
      (by norm_num) (low_reference_cutoff (by norm_num)))
    (transport_mass_floor_sound (rankin_reference_box_sound lowRankin100Schedule (by norm_num))
      (by norm_num) (low_reference_cutoff (by norm_num)))

private def lowVolterraFloors : VolterraBounds :=
  combineLowMass
    (transportMassFloor (fixedReferenceBox FixedVolterra10At64.rows FixedVolterra10At64.bestIndex
      10 FixedVolterra10At64.mesh) 10)
    (combineLowMass
      (transportMassFloor (fixedReferenceBox FixedVolterra20At64.rows FixedVolterra20At64.bestIndex
        20 FixedVolterra20At64.mesh) 20)
      (combineLowMass
        (transportMassFloor (fixedReferenceBox FixedVolterra45At128.rows FixedVolterra45At128.bestIndex
          45 FixedVolterra45At128.mesh) 45)
        (transportMassFloor (fixedReferenceBox FixedVolterra100At128.rows FixedVolterra100At128.bestIndex
          100 FixedVolterra100At128.mesh) 100)))

private theorem low_volterra_floors_sound : VolterraSound lowVolterraFloors :=
  combine_low_mass_sound
    (transport_mass_floor_sound (fixed_reference_box_sound fixed_volterra_10_sound (by decide) (by decide))
      (by norm_num) (low_reference_cutoff (by norm_num)))
    (combine_low_mass_sound
      (transport_mass_floor_sound (fixed_reference_box_sound fixed_volterra_20_sound (by decide) (by decide))
        (by norm_num) (low_reference_cutoff (by norm_num)))
      (combine_low_mass_sound
        (transport_mass_floor_sound (fixed_reference_box_sound fixed_volterra_45_sound (by decide) (by decide))
          (by norm_num) (low_reference_cutoff (by norm_num)))
        (transport_mass_floor_sound (fixed_reference_box_sound fixed_volterra_100_sound (by decide) (by decide))
          (by norm_num) (low_reference_cutoff (by norm_num)))))

/-- Pointwise lower mass from the four fixed-point tables and the two
Rankin meshes, with transport to lower log heights. -/
def lowVolterraRankinBox : VolterraBounds := combineLowMass lowVolterraFloors lowRankinFloors

theorem low_volterra_rankin_box_sound : VolterraSound lowVolterraRankinBox :=
  combine_low_mass_sound low_volterra_floors_sound low_rankin_floors_sound

end
end TwinJacobsthal.Stage1
