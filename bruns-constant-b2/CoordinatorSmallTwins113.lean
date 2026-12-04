import CoordinatorV40Count112

namespace TwinBrunSieve.Certificate113Counts
open Certificate112Counts Certificate112V40 Certificate111Quarter
open Certificate53 Certificate56 Certificate69
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Change of argument relating the two distinct sieve cutoffs. -/
noncomputable def cutoffRescale : ℝ := (748251/125000)/v40Scale

theorem cutoff_rescale_ge_one : 1 ≤ cutoffRescale := by
  norm_num [cutoffRescale, v40Scale]

theorem cutoff_rescale_le_square :
    cutoffRescale ≤ (100005167/100000000 : ℝ)^2 := by
  norm_num [cutoffRescale, v40Scale]

theorem v40_cutoff_eq_rescaled {y : ℝ} (hy : 0 ≤ y) :
    v40Cutoff y = siftingCutoff (cutoffRescale*y) := by
  rw [siftingCutoff_eq_explicit_sqrt, v40Cutoff, ← Real.sqrt_eq_rpow]
  congr 1
  unfold cutoffRescale
  ring

theorem rescaled_sqrt_le {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (cutoffRescale*y) ≤ (100005167/100000000)*Real.sqrt y := by
  have hk : 0 ≤ cutoffRescale := le_trans (by norm_num) cutoff_rescale_ge_one
  have hs := Real.sq_sqrt (mul_nonneg hk hy)
  have ht := Real.sq_sqrt hy
  have hb := mul_le_mul_of_nonneg_right cutoff_rescale_le_square hy
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg y))).mp
  nlinarith only [hs, ht, hb]

/-- Corrected, explicitly rounded bound at the larger V40 cutoff. -/
theorem v40_cutoff_count_00846109 {y : ℝ} (hy : 4000000000000000000 ≤ y) :
    (twinPrimeCount (v40Cutoff y):ℝ) < (846109/100000000)*Real.sqrt y := by
  have hy0 : 0 ≤ y := by linarith
  have hscale : y ≤ cutoffRescale*y := by
    nlinarith only [mul_le_mul_of_nonneg_right cutoff_rescale_ge_one hy0]
  have h := cutoff_count_00846065 (hy.trans hscale)
  rw [← v40_cutoff_eq_rescaled hy0] at h
  have hs := mul_le_mul_of_nonneg_left (rescaled_sqrt_le hy0)
    (by norm_num : (0:ℝ) ≤ 846065/100000000)
  have hr := Real.sqrt_nonneg y
  calc
    (twinPrimeCount (v40Cutoff y):ℝ) < (846065/100000000)*Real.sqrt (cutoffRescale*y) := h
    _ ≤ (846109/100000000)*Real.sqrt y := by nlinarith only [hs, hr]

theorem v40_small_twin_correction {y a b : ℝ} (hy : 4000000000000000000 ≤ y) :
    1+((smallTwinPrimeInterval a b (v40Cutoff y)).card:ℝ) <
      (846109/100000000)*Real.sqrt y := by
  have hQ := v40_cutoff_ge_three (show 500000000000 ≤ y by linarith)
  have h := smallTwin_correction_le_count (x:=a) (y:=b) hQ
  have hc : 1+((smallTwinPrimeInterval a b (v40Cutoff y)).card:ℝ) ≤
      (twinPrimeCount (v40Cutoff y):ℝ) := by exact_mod_cast h
  exact hc.trans_lt (v40_cutoff_count_00846109 hy)

theorem v40_cutoff_le_040875_sqrt {y : ℝ} (hy : 0 ≤ y) :
    v40Cutoff y ≤ (40875/100000)*Real.sqrt y := by
  have hs : (v40Cutoff y)^2 = y/v40Scale := by
    rw [v40Cutoff, ← Real.rpow_mul_natCast (div_nonneg hy v40_scale_positive.le)]
    norm_num
  have ht := Real.sq_sqrt hy
  have hQ : 0 ≤ v40Cutoff y := Real.rpow_nonneg (div_nonneg hy v40_scale_positive.le) _
  apply (sq_le_sq₀ hQ (mul_nonneg (by norm_num) (Real.sqrt_nonneg y))).mp
  norm_num [v40Scale] at hs
  nlinarith only [hs, ht, hy]

end TwinBrunSieve.Certificate113Counts
