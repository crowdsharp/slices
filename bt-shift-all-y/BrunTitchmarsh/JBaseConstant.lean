import BrunTitchmarsh.JBaseSummability
import BrunTitchmarsh.HarmonicScaling
import BrunTitchmarsh.JAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery

/-! Identification of the base residual constant with an absolutely convergent
logarithmic moment. The further prime-sum evaluation is a separate step. -/
namespace BrunTitchmarsh
open Finset Filter Topology

theorem jBase_harmonic_summand_zero {X : ℝ} (hX : 0 ≤ X) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊X⌋₊) :
    (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) = 0 := by
  by_cases hd0 : d = 0
  · simp [hd0]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hdf : ⌊X⌋₊ < d := by simpa [mem_Icc, hd1] using hd
  have hxd : X < (d : ℝ) := (Nat.floor_lt hX).mp hdf
  have hxdiv : X / (d : ℝ) < 1 := (div_lt_one (by positivity)).mpr hxd
  have hf : ⌊X / d⌋₊ = 0 := Nat.floor_eq_zero.mpr hxdiv
  simp [hf]

theorem jSum_one_harmonic_tsum {X : ℝ} (hX : 0 ≤ X) :
    jSum 1 X = ∑' d : ℕ, (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊) (fun d hd => jBase_harmonic_summand_zero hX hd)]
  exact jSum_one_harmonic_convolution X

theorem jSum_one_sub_harmonic_tsum {X : ℝ} (hX : 0 ≤ X) :
    jSum 1 X - (harmonic ⌊X⌋₊ : ℝ) = ∑' d : ℕ, (jBaseWeight d / (d : ℝ)) *
      ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ)) := by
  have ha : Summable (fun d : ℕ => (jBaseWeight d / (d : ℝ)) * (harmonic ⌊X / d⌋₊ : ℝ)) :=
    summable_of_ne_finset_zero (s := Icc 1 ⌊X⌋₊) (fun d hd => jBase_harmonic_summand_zero hX hd)
  have hb := jBaseWeight_div_summable.mul_right (harmonic ⌊X⌋₊ : ℝ)
  simp_rw [mul_sub]
  rw [ha.tsum_sub hb, ← jSum_one_harmonic_tsum hX, tsum_mul_right, jBaseWeight_sum_div, one_mul]

theorem jBase_scaled_harmonic_dominated {X : ℝ} (hX : 1 ≤ X) (d : ℕ) :
    ‖(jBaseWeight d / (d : ℝ)) * ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))‖ ≤
      |jBaseWeight d| / (d : ℝ) * (1 + Real.log d) := by
  by_cases hd : d = 0
  · simp [hd]
  rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (harmonic_scaled_difference_bound hX (Nat.one_le_iff_ne_zero.mpr hd)) (by positivity)

theorem tendsto_jSum_one_sub_harmonic_moment :
    Tendsto (fun X : ℝ => jSum 1 X - (harmonic ⌊X⌋₊ : ℝ)) atTop
      (𝓝 (-(∑' d : ℕ, jBaseWeight d / (d : ℝ) * Real.log d))) := by
  have hlim (d : ℕ) : Tendsto
      (fun X : ℝ => (jBaseWeight d / (d : ℝ)) *
        ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))) atTop
      (𝓝 (-(jBaseWeight d / (d : ℝ) * Real.log d))) := by
    by_cases hd : d = 0
    · simp only [hd, Nat.cast_zero, div_zero, zero_mul, neg_zero]
      exact tendsto_const_nhds
    simpa only [mul_neg] using (tendsto_harmonic_scaled_difference
      (Nat.one_le_iff_ne_zero.mpr hd)).const_mul (jBaseWeight d / (d : ℝ))
  have hbound : ∀ᶠ X : ℝ in atTop, ∀ d : ℕ,
      ‖(jBaseWeight d / (d : ℝ)) * ((harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))‖ ≤
      |jBaseWeight d| / (d : ℝ) * (1 + Real.log d) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact jBase_scaled_harmonic_dominated hX
  have h := tendsto_tsum_of_dominated_convergence jBaseWeight_log_majorant_summable hlim hbound
  simp only [tsum_neg] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (jSum_one_sub_harmonic_tsum hX).symm

theorem tendsto_jSum_one_sub_harmonic_constant :
    Tendsto (fun X : ℝ => jSum 1 X - (harmonic ⌊X⌋₊ : ℝ)) atTop (𝓝 (jConstant 1)) := by
  have hd : density 1 = 1 := by norm_num [density_eq_totient]
  have h := (tendsto_jSum_sub_log (by norm_num : 0 < 1)).sub tendsto_harmonic_floor_sub_log
  simp only [hd, one_mul, jLogConstant, add_sub_cancel_right] at h
  convert h using 1
  funext X
  ring

theorem jConstant_one_eq_log_moment :
    jConstant 1 = -(∑' d : ℕ, jBaseWeight d / (d : ℝ) * Real.log d) :=
  tendsto_nhds_unique tendsto_jSum_one_sub_harmonic_constant tendsto_jSum_one_sub_harmonic_moment

end BrunTitchmarsh
