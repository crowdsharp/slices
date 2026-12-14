import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Real Quadratic Dirichlet Regulator Value L(1, χ₈) = log(1 + √2) / √2 ≥ C (Silver-Ratio Unit Floor) (`log(1 + sqrt(2)) / sqrt(2) = L(1, chi_8) >= C  (3/5 -> sharp 0.623225240...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.log (1 + Real.sqrt 2) / Real.sqrt 2
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ u)

theorem target_bound : target_pred (6232252401 / 10000000000) := by
  refine ⟨by simp, ?_⟩
  change (6232252401 / 10000000000 : ℝ) ≤ Real.log (1 + Real.sqrt 2) / Real.sqrt 2
  have hslo : (1.414213562373 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hshi : Real.sqrt 2 ≤ (1.414213562374 : ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  let t : ℝ := 0.414213562373
  have harg : (1 + t) / (1 - t) ≤ 1 + Real.sqrt 2 := by
    calc
      (1 + t) / (1 - t) ≤ 1 + (1.414213562373 : ℝ) := by norm_num [t]
      _ ≤ 1 + Real.sqrt 2 := by linarith
  have hlog := Real.log_le_log (show 0 < (1 + t) / (1 - t) by norm_num [t]) harg
  have hsum := Real.sum_range_le_log_div (x := t) (by norm_num [t]) (by norm_num [t]) 15
  have hn : (6232252401 / 10000000000 : ℝ) * 1.414213562374 ≤
      2 * (∑ i ∈ Finset.range 15, t ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [t, Finset.sum_range_succ]
  have hmul := mul_le_mul_of_nonneg_left hshi (by norm_num : 0 ≤ (6232252401 / 10000000000 : ℝ))
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  linarith only [hlog, hsum, hn, hmul]

#print axioms target_bound

end SharpBounds
