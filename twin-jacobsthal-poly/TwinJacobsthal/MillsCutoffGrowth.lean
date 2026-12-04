import TwinJacobsthal.MillsSixWheel

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- The manuscript's maximum cutoff has the expected power upper bound;
the logarithmic arm is eventually dominated as well. -/
theorem millsPaperRoughCutoff_eventually_le_power {β : ℝ} (hβ : 1 ≤ β) (r : ℕ) :
    ∀ᶠ x : ℝ in atTop, millsPaperRoughCutoff β r x ≤
      2 ^ (β / ((r : ℝ) + 1)) * x ^ (β / ((r : ℝ) + 1)) := by
  have hd : 0 < β / ((r : ℝ) + 1) := by positivity
  have hg := (isLittleO_log_rpow_atTop hd).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hg, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : Real.log x ≤ x ^ (β / ((r : ℝ) + 1)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), one_mul] using hx
  have htwo : 1 ≤ (2 : ℝ) ^ (β / ((r : ℝ) + 1)) := Real.one_le_rpow (by norm_num) hd.le
  apply max_le
  · exact hl.trans (by nlinarith [Real.rpow_pos_of_pos hx0 (β / ((r : ℝ) + 1))])
  · have ht : 0 ≤ (x + 1) ^ β - 1 := by
      have := Real.one_le_rpow (show 1 ≤ x + 1 by linarith) (by linarith : 0 ≤ β)
      linarith
    have hp := Real.rpow_le_rpow ht (show (x + 1) ^ β - 1 ≤ (x + 1) ^ β by linarith)
      (by positivity : 0 ≤ 1 / ((r : ℝ) + 1))
    rw [← Real.rpow_mul (by linarith : 0 ≤ x + 1), mul_one_div] at hp
    have hb := Real.rpow_le_rpow (by linarith : 0 ≤ x + 1)
      (show x + 1 ≤ 2 * x by linarith) hd.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le] at hb
    exact hp.trans hb

theorem millsPaperRoughCutoff_log_eventually_le {β : ℝ} (hβ : 1 ≤ β) (r : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.log (millsPaperRoughCutoff β r x) ≤
      (2 * (β / ((r : ℝ) + 1))) * Real.log x := by
  have hd : 0 < β / ((r : ℝ) + 1) := by positivity
  filter_upwards [millsPaperRoughCutoff_eventually_le_power hβ r,
    millsPaperRoughCutoff_eventually_ge_two hβ r, eventually_ge_atTop (2 : ℝ)]
    with x hx hz hx2
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < millsPaperRoughCutoff β r x := by linarith
  have hh := Real.log_le_log hz0 hx
  rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow hx0] at hh
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
  nlinarith

theorem millsPaperRoughCutoff_power_isBigO {β s : ℝ} (hβ : 1 ≤ β) (hs : 0 ≤ s) (r : ℕ) :
    (fun x : ℝ => millsPaperRoughCutoff β r x ^ s) =O[atTop]
      (fun x : ℝ => x ^ (β / ((r : ℝ) + 1) * s)) := by
  apply IsBigO.of_bound (((2 : ℝ) ^ (β / ((r : ℝ) + 1))) ^ s)
  filter_upwards [millsPaperRoughCutoff_eventually_le_power hβ r,
    millsPaperRoughCutoff_eventually_ge_two hβ r, eventually_gt_atTop (0 : ℝ)]
    with x hx hz hx0
  have hz0 : 0 ≤ millsPaperRoughCutoff β r x := by linarith
  have hh := Real.rpow_le_rpow hz0 hx hs
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_nonneg hx0.le _),
    ← Real.rpow_mul hx0.le] at hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz0 _),
    abs_of_pos (Real.rpow_pos_of_pos hx0 _)] using hh

/-- The actual max/log cutoff, not just its idealized power, satisfies the
strict sieve exponent gap in the original parameter range. -/
theorem millsPaperRoughCutoff_sieve_power_isLittleO {r : ℕ} (hr : 4 ≤ r) {β : ℝ}
    (hβ : millsSieveThreshold r < β) :
    (fun x : ℝ => millsPaperRoughCutoff β r x ^ (277 / 64 : ℝ)) =o[atTop]
      powerLogScale (β - 1) := by
  have hb : 1 < β := (millsSieveThreshold_gt_one hr).trans hβ
  have hgap : β / ((r : ℝ) + 1) * (277 / 64 : ℝ) < β - 1 := by
    have hg := (mills_sieve_exponent_gap_iff hr β).mpr hβ
    convert hg using 1
    field_simp
    ring
  exact (millsPaperRoughCutoff_power_isBigO hb.le (by norm_num : (0 : ℝ) ≤ 277 / 64) r).trans_isLittleO
    (power_isLittleO_powerLogScale _ _ hgap)

/-- A logarithmic main-term enclosure at z transfers to the x-scale with
an explicit positive constant. -/
theorem mills_cutoff_log_main_transfer {β A : ℝ} (hβ : 1 ≤ β) (hA : 0 < A) (r : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (A / ((2 * (β / ((r : ℝ) + 1))) ^ 2)) / (Real.log x)^2 ≤
        A / (Real.log (millsPaperRoughCutoff β r x))^2 := by
  have hd : 0 < 2 * (β / ((r : ℝ) + 1)) := by positivity
  filter_upwards [millsPaperRoughCutoff_log_eventually_le hβ r,
    millsPaperRoughCutoff_eventually_ge_two hβ r, eventually_gt_atTop (1 : ℝ)]
    with x hx hz hx1
  have hz1 : 1 < millsPaperRoughCutoff β r x := by linarith
  have hzlog := Real.log_pos hz1
  have hxlog := Real.log_pos hx1
  have hsq : (Real.log (millsPaperRoughCutoff β r x))^2 ≤
      (2 * (β / ((r : ℝ) + 1)))^2 * (Real.log x)^2 := by nlinarith
  have hh := div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hzlog) hsq
  simpa only [div_div] using hh

end
end TwinJacobsthal
