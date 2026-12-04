import Pass54ShortEnergy

namespace TwinBrunSieve.Certificate55
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54

/-- Fold any continuous real profile about the midpoint of the unit interval. -/
theorem unit_interval_fold {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) :
    (∫ v in (0 : ℝ)..1, f v) =
      ∫ v in (0 : ℝ)..(1/2 : ℝ), f v+f (1-v) := by
  have hl : IntervalIntegrable f volume 0 (1/2) :=
    (hc.mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])).intervalIntegrable_of_Icc (by norm_num)
  have hr : IntervalIntegrable f volume (1/2) 1 :=
    (hc.mono (by intro v hv; constructor <;> linarith [hv.1,hv.2])).intervalIntegrable_of_Icc (by norm_num)
  have hrc : IntervalIntegrable (fun v => f (1-v)) volume 0 (1/2) := by
    convert hr.symm.comp_sub_left 1 using 1 <;> norm_num
  have he : (∫ v in (0 : ℝ)..(1/2 : ℝ), f (1-v)) = ∫ v in (1/2 : ℝ)..1, f v := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,← he,
    ← intervalIntegral.integral_add hl hrc]

theorem profile_square_intervalIntegrable :
    IntervalIntegrable (fun v => (vaalerJhatContinuous v)^2) volume 0 1 :=
  (vaalerJhatContinuous_continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one

theorem profile_triangle_continuousOn :
    ContinuousOn (fun v => (1-v)*vaalerJhatContinuous v) (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).mul vaalerJhatContinuous_continuousOn

theorem profile_triangle_intervalIntegrable :
    IntervalIntegrable (fun v => (1-v)*vaalerJhatContinuous v) volume 0 1 :=
  profile_triangle_continuousOn.intervalIntegrable_of_Icc zero_le_one

end TwinBrunSieve.Certificate55
