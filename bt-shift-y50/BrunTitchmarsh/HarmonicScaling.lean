import BrunTitchmarsh.HarmonicLogError
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform domination and limits for harmonics at scaled real cutoffs. -/
namespace BrunTitchmarsh
open Finset Filter Topology

theorem harmonic_nonneg_real (N : ℕ) : (0 : ℝ) ≤ harmonic N := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact sum_nonneg (fun _ _ => by positivity)

theorem harmonic_mono_real {M N : ℕ} (h : M ≤ N) : (harmonic M : ℝ) ≤ harmonic N := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem harmonic_scaled_difference_bound {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |(harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ)| ≤ 1 + Real.log d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm : (harmonic ⌊X / d⌋₊ : ℝ) ≤ harmonic ⌊X⌋₊ :=
    harmonic_mono_real (Nat.floor_mono (div_le_self (by linarith) hd1))
  rw [abs_of_nonpos (sub_nonpos.mpr hm)]
  have hhi := harmonic_floor_le_one_add_log X hX
  by_cases hdiv : 1 ≤ X / (d : ℝ)
  · have hlo := log_le_harmonic_floor (X / (d : ℝ)) (by linarith)
    rw [Real.log_div (by linarith : X ≠ 0) (ne_of_gt hd0)] at hlo
    linarith
  · have hxd : X ≤ (d : ℝ) := by
      have h := (div_lt_one hd0).mp (lt_of_not_ge hdiv)
      exact h.le
    have hlog := Real.log_le_log (by linarith : 0 < X) hxd
    have hlo := harmonic_nonneg_real ⌊X / d⌋₊
    linarith

theorem tendsto_harmonic_floor_sub_log :
    Tendsto (fun X : ℝ => (harmonic ⌊X⌋₊ : ℝ) - Real.log X)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun X : ℝ => 1 / (⌊X⌋₊ : ℝ)) atTop (𝓝 0) := by
    have hfloor : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ))
    rw [show (fun X : ℝ => 1 / (⌊X⌋₊ : ℝ)) =
        (fun r : ℝ => r⁻¹) ∘ (fun X : ℝ => (⌊X⌋₊ : ℝ)) by ext X; simp [one_div]]
    exact tendsto_inv_atTop_zero.comp hfloor
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hi
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  simpa only [Real.norm_eq_abs] using harmonic_floor_sub_log_gamma_abs hX

theorem tendsto_harmonic_scaled_difference {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun X : ℝ => (harmonic ⌊X / d⌋₊ : ℝ) - (harmonic ⌊X⌋₊ : ℝ))
      atTop (𝓝 (-Real.log d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hscale : Tendsto (fun X : ℝ => X / (d : ℝ)) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using
      (tendsto_id : Tendsto (fun X : ℝ => X) atTop atTop).atTop_mul_const (inv_pos.mpr hd0)
  have h := ((tendsto_harmonic_floor_sub_log.comp hscale).sub
    tendsto_harmonic_floor_sub_log).sub_const (Real.log d)
  simp only [sub_self, zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp
  rw [Real.log_div (by linarith : X ≠ 0) (ne_of_gt hd0)]
  ring

end BrunTitchmarsh
