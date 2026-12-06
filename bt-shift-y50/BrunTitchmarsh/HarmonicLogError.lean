import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Explicit harmonic/logarithm errors, retaining the Euler constant. -/
namespace BrunTitchmarsh

theorem harmonic_sub_log_gamma_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant ∧
      (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant ≤ 1 / (N : ℝ) := by
  have hn : N ≠ 0 := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlo := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  simp only [Real.eulerMascheroniSeq', hn, if_false] at hlo
  have hhi := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  simp only [Real.eulerMascheroniSeq] at hhi
  have hlog : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 / (N : ℝ) := by
    rw [← Real.log_div (by positivity) (ne_of_gt hn0)]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
    have hid : ((N : ℝ) + 1) / N - 1 = 1 / (N : ℝ) := by field_simp <;> ring
    rwa [hid] at h
  constructor <;> linarith

theorem harmonic_sub_log_gamma_abs {N : ℕ} (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant| ≤ 1 / (N : ℝ) := by
  rw [abs_of_nonneg (harmonic_sub_log_gamma_bounds hN).1]
  exact (harmonic_sub_log_gamma_bounds hN).2

/-- The floor error includes both the harmonic error and the logarithm shift. -/
theorem harmonic_floor_sub_log_gamma_abs {X : ℝ} (hX : 1 ≤ X) :
    |(harmonic ⌊X⌋₊ : ℝ) - Real.log X - Real.eulerMascheroniConstant| ≤
      1 / (⌊X⌋₊ : ℝ) := by
  have hN : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have hn0 : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)
  have hf : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hf' : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hlog0 : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X := Real.log_le_log hn0 hf
  have hlog1 : Real.log X - Real.log (⌊X⌋₊ : ℝ) ≤ 1 / (⌊X⌋₊ : ℝ) := by
    rw [← Real.log_div (by linarith) (ne_of_gt hn0)]
    calc
      _ ≤ X / (⌊X⌋₊ : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 1 / (⌊X⌋₊ : ℝ) := by
        apply (le_div_iff₀ hn0).mpr
        have hd : X / (⌊X⌋₊ : ℝ) * (⌊X⌋₊ : ℝ) = X := div_mul_cancel₀ _ (ne_of_gt hn0)
        nlinarith
  have h := harmonic_sub_log_gamma_bounds hN
  rw [abs_le]
  constructor <;> linarith

end BrunTitchmarsh
