/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b47-gv-rate-delta-quarter/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified lower bound `C ≤ 1 - H₂(1/4)` on the Gilbert–Varshamov
    rate at relative distance `δ = 1/4` (`1 - H₂(1/4) = (3/4) * log₂ 3 - 1 ≈ 0.1887218755`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h2 : ℝ := -((1 : ℝ) / 4) * (Real.log ((1 : ℝ) / 4) / Real.log 2) -
      ((3 : ℝ) / 4) * (Real.log ((3 : ℝ) / 4) / Real.log 2)
  (∀ p ∈ Set.Ioo (0 : ℝ) 1, -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) ≤ 1) ∧
  C ≤ 1 - h2

theorem target_bound : target_pred (0.1887218749 : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro p hp
    have he : -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) =
        Real.binEntropy p / Real.log 2 := by
      rw [Real.binEntropy, Real.log_inv, Real.log_inv]
      ring
    rw [he, div_le_iff₀ h₂, one_mul]
    exact Real.binEntropy_le_log_two
  · change 0.1887218749 ≤ 1 - (-((1 : ℝ) / 4) * (Real.log (1 / 4) / Real.log 2) -
        ((3 : ℝ) / 4) * (Real.log (3 / 4) / Real.log 2))
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
      Real.log_div (by norm_num) (by norm_num)]
    have h₄ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h₄]
    have he : 1 - (-(1 / 4 : ℝ) * ((0 - 2 * Real.log 2) / Real.log 2) -
      (3 / 4 : ℝ) * ((Real.log 3 - 2 * Real.log 2) / Real.log 2)) =
        ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) / Real.log 2 := by
      field_simp
      <;> ring
    rw [he, le_div_iff₀ h₂]
    have h₃ : (3 / 4 : ℝ) * 1.0986122885 ≤ (3 / 4 : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (by norm_num)
    have h₂' : (1.1887218749 : ℝ) * Real.log 2 ≤ 1.1887218749 * 0.6931471808 :=
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num)
    have hc : (1.1887218749 : ℝ) * 0.6931471808 ≤ (3 / 4 : ℝ) * 1.0986122885 := by norm_num
    linear_combination h₃ + h₂' + hc

#print axioms target_bound

end SharpBounds
