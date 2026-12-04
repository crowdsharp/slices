import TwinJacobsthal.Stage1PriorityTwoMassTransport
import TwinJacobsthal.Stage1FixedVolterra225At128Checked
import TwinJacobsthal.Stage1FixedVolterra225At128Inputs
import TwinJacobsthal.Stage1FixedVolterra

namespace TwinJacobsthal.Stage1

open FixedVolterra225At128
open private ray_grid_indices from TwinJacobsthal.Stage1VolterraRayTable

noncomputable section
set_option maxRecDepth 18000

private theorem low_mesh_bounds : VolterraRayBoundsSound 225 where
  starting hz hu hl := volterra_starting_sound hz (by norm_num) hu hl (by simp)
  rawLower hz hu hl := volterra_raw_lower none hz (by norm_num) hu hl (by simp)
  rawUpper hz hu hl := volterra_raw_upper none hz (by norm_num) hu hl (by simp)
  reciprocal hz ht hl := volterra_reciprocal_sound none hz ht hl (by simp)

/-- The rounded bases, relative density bounds, and recurrence cells
give an exact lower-height Selberg mass table. -/
theorem volterra_225_table_sound : rows.Sound 225 mesh := by
  change ∀ i < 481, rows.CellSound 225 mesh i
  exact fixed_volterra_prefix_sound low_mesh_bounds (by decide) all_rows rounded_base
    (fun k hk => rounded_density k (show k < 353 from hk))

/-- Use the lower adjacent table cell when its height is available. -/
def volterra225Box : VolterraBounds := fun h b u =>
  let j := rayGridLowerIndex mesh u
  let fallback := volterraStartingBox h b u
  if 225 ≤ h ∧ j < rows.size
  then (volterraFixedValue (rows.atIndex j).1, fallback.2)
  else fallback

theorem volterra225_box_sound : VolterraSound volterra225Box := by
  intro z h u b hz hh hu hLo hHi
  have hBase := volterra_starting_sound hz hh hu hLo hHi
  unfold volterra225Box
  dsimp only
  split_ifs with hFits
  · obtain ⟨hHt, hj⟩ := hFits
    have hLog := (Rat.cast_le (K:=ℝ).mpr hHt).trans hLo
    obtain ⟨hFloor, _⟩ := ray_grid_indices (mesh:=mesh) (by decide) hu
    refine ⟨(volterra_225_table_sound _ hj hz hLog).1.trans ?_, hBase.2⟩
    exact smooth_mass_mono z (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ z) (Rat.cast_le.mpr hFloor))
  · exact hBase

/-- At a lower height, evaluate the reference floor with a smaller radius
so that the absolute Selberg level stays within the target level. -/
def transportMassFloor (box : VolterraBounds) (threshold : ℚ) : VolterraBounds :=
  fun h b u =>
    if threshold ≤ h then box h b u
    else ((box threshold none (u*h/threshold)).1, (volterraStartingBox h b u).2)

theorem transport_mass_floor_sound {box : VolterraBounds} (hBox : VolterraSound box)
    {threshold : ℚ} (hThreshold : 0 < threshold)
    (hLarge : (1009:ℝ) ≤ Real.exp (threshold:ℝ)) :
    VolterraSound (transportMassFloor box threshold) := by
  intro z h u b hz hh hu hLo hHi
  unfold transportMassFloor
  split_ifs with hA
  · exact hBox hz hh hu hLo hHi
  refine ⟨?_, (volterra_starting_sound hz hh hu hLo hHi).2⟩
  let v := u*h/threshold
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvu : v ≤ u := by
    exact (div_le_iff₀ hThreshold).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hA) hu)
  have hz0 : 0 < z := by linarith
  by_cases hZ : (threshold:ℝ) ≤ Real.log z
  · exact (hBox (height:=threshold) (u:=v) (ceiling:=none)
      hz hThreshold hv hZ (by simp)).1.trans
      (smooth_mass_mono z (Real.rpow_le_rpow_of_exponent_le (by linarith) (Rat.cast_le.mpr hvu)))
  let w : ℝ := Real.exp (threshold:ℝ)
  have hw : z ≤ w := by
    rw [← Real.exp_log hz0]
    exact Real.exp_le_exp.mpr (le_of_not_ge hZ)
  have hLogw : (threshold:ℝ) ≤ Real.log w := by simp [w]
  have hLevel : w^(v:ℝ) ≤ z^(u:ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < w), Real.rpow_def_of_pos hz0, Real.exp_le_exp]
    simp only [w, Real.log_exp, v, Rat.cast_div, Rat.cast_mul]
    have hT : (threshold:ℝ) ≠ 0 := (Rat.cast_pos.mpr hThreshold).ne'
    have hMul := mul_le_mul_of_nonneg_right hLo (Rat.cast_nonneg.mpr hu)
    have hScale : (threshold:ℝ)*((u:ℝ)*(h:ℝ)/(threshold:ℝ)) = (h:ℝ)*(u:ℝ) := by
      field_simp [hT]
      ring
    linarith only [hMul, hScale]
  exact (hBox (height:=threshold) (u:=v) (ceiling:=none)
    hLarge hThreshold hv hLogw (by simp)).1.trans
    ((smooth_mass_cutoff_antitone hw (by positivity)).trans (smooth_mass_mono z hLevel))

private theorem cutoff_1009_le_exp_100 : (1009:ℝ) ≤ Real.exp 100 := by
  have hb := (Subcubic.Pass110.log_bounds 1009 (by norm_num)).2
  have hc := Rat.cast_le (K:=ℝ).mpr
    (show Subcubic.Pass110.upperLog 1009 ≤ (100:ℚ) by decide +kernel)
  have h : Real.log (1009:ℝ) ≤ 100 := by simpa only [Rat.cast_ofNat] using hb.trans hc
  calc
    (1009:ℝ) = Real.exp (Real.log 1009) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

def transportedVolterra225Box : VolterraBounds := transportMassFloor volterra225Box 225

theorem transported_volterra_225_box_sound : VolterraSound transportedVolterra225Box :=
  transport_mass_floor_sound volterra225_box_sound (by norm_num)
    (cutoff_1009_le_exp_100.trans (Real.exp_le_exp.mpr (by norm_num)))

def transportedSaddleBox : VolterraBounds := transportMassFloor saddleSeedBox 100

theorem transported_saddle_box_sound : VolterraSound transportedSaddleBox :=
  transport_mass_floor_sound saddle_seed_box_sound (by norm_num) cutoff_1009_le_exp_100

end
end TwinJacobsthal.Stage1
