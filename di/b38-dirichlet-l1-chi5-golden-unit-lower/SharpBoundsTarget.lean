import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Dirichlet Real Quadratic L-Value Lower Bound L(1, χ₅) = 2 log((1 + √5)/2) / √5 ≥ C (`C <= 2 * log((1 + sqrt(5)) / 2) / sqrt(5)  (L(1, chi_5) = 0.43040894...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ φ : ℝ, 0 < φ ∧ φ ^ 2 = φ + 1 → C * Real.sqrt 5 ≤ 2 * Real.log φ

theorem target_bound : target_pred (4304089409 / 10000000000) := by
  intro φ hφ
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hsp : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have he : φ = (1 + Real.sqrt 5) / 2 := by
    have hsq : (2 * φ - 1) ^ 2 = (Real.sqrt (5 : ℝ)) ^ 2 := by nlinarith [hφ.2]
    have hφ' : 0 ≤ 2 * φ - 1 := by nlinarith [hφ.2, hφ.1]
    have h := (sq_eq_sq₀ hφ' hsp.le).mp hsq
    linarith
  rw [he]
  have hslo : (2.236067977499 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hshi : Real.sqrt 5 ≤ (2.236067977500 : ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  let t : ℝ := 0.236067977499
  have harg : (1 + t) / (1 - t) ≤ (1 + Real.sqrt 5) / 2 := by
    calc
      (1 + t) / (1 - t) ≤ (1 + 2.236067977499) / 2 := by norm_num [t]
      _ ≤ (1 + Real.sqrt 5) / 2 := by linarith
  have hlog := Real.log_le_log (show 0 < (1 + t) / (1 - t) by norm_num [t]) harg
  have hsum := Real.sum_range_le_log_div (x := t) (by norm_num [t]) (by norm_num [t]) 10
  have hn : (4304089409 / 10000000000 : ℝ) * 2.236067977500 ≤
      4 * (∑ i ∈ Finset.range 10, t ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [t, Finset.sum_range_succ]
  have hmul := mul_le_mul_of_nonneg_left hshi (by norm_num : 0 ≤ (4304089409 / 10000000000 : ℝ))
  linarith only [hlog, hsum, hn, hmul]

#print axioms target_bound

end SharpBounds
