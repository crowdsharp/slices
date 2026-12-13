import LandauRamanujanDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LandauRamanujanDag.SmallNLogCalibrationAdapter


theorem small_n_log_calibration_ok : LandauRamanujanDag.Specs.SmallNLogCalibrationAdapterSpec := by
  classical
  intro h
  obtain ⟨K, C₀, T, hK, hC₀, _, hT⟩ := h
  let e := fun N : ℕ =>
    |(Specs.twoSquaresCount N : ℝ) - K * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))|
  let d := fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
  have hd (N : ℕ) (hN : 4 ≤ N) : 0 < d N := by
    have hN' : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    exact div_pos (by linarith) (Real.rpow_pos_of_pos hl _)
  have extend (L : ℕ) (hL : ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 4 ≤ N → L ≤ N →
      e N ≤ U * d N) :
      ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 4 ≤ N → e N ≤ U * d N := by
    induction L with
    | zero =>
      obtain ⟨U, hU, h⟩ := hL
      exact ⟨U, hU, fun N hN => h N hN (Nat.zero_le N)⟩
    | succ L ih =>
      obtain ⟨U, hU, h⟩ := hL
      apply ih
      refine ⟨max U (e L / d L), hU.trans_le (le_max_left _ _), ?_⟩
      intro N hN hLN
      by_cases heq : N = L
      · subst N
        exact (div_le_iff₀ (hd L hN)).mp (le_max_right _ _)
      · exact (h N hN (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd N hN).le)
  obtain ⟨U, hU, hu⟩ := extend T
    ⟨C₀, hC₀, fun N _ hTN => by
      simpa only [e, d, div_eq_mul_inv, ← mul_assoc] using hT N hTN⟩
  refine ⟨K, U, hK, hU, ?_⟩
  intro N hN
  change e N ≤ U * (N : ℝ) / ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2))
  simpa only [d, div_eq_mul_inv, ← mul_assoc] using hu N hN

end LandauRamanujanDag.SmallNLogCalibrationAdapter
