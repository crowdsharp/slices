/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b80-full-4shift-entropy/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

namespace CrowdSharpLogFour

private noncomputable def series : ℝ := ∑ i ∈ Finset.range 89, (1 / 2 : ℝ)^(i+1)/(i+1)

theorem log_four_bracket :
    (1.386294361119890618834464 : ℝ) ≤ Real.log 4 ∧
      Real.log 4 ≤ (1.386294361119890618834465 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1/2:ℝ)| < 1 by norm_num) 89
  have he : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show 1-(1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  have herr : |series - Real.log 2| ≤ (1/2:ℝ)^89 := by
    convert h using 1
    · rw [he]; rfl
    · norm_num [abs_of_nonneg]
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)*(2:ℝ) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  constructor
  · calc
      _ ≤ 2 * (series - (1/2:ℝ)^89) := by norm_num [series,Finset.sum_range_succ]
      _ ≤ _ := by rw [h2]; linarith only [(abs_le.mp herr).2]
  · calc
      _ ≤ 2 * (series + (1/2:ℝ)^89) := by rw [h2]; linarith only [(abs_le.mp herr).1]
      _ ≤ _ := by norm_num [series,Finset.sum_range_succ]

end CrowdSharpLogFour

namespace SharpBounds

/-- Topological entropy of the full 4-shift `Real.log 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h : ℝ := Real.log 4
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ h)

theorem target_bound : target_pred (1.386294361119890618834464) := by
  change (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧ (1.386294361119890618834464 : ℝ) ≤ Real.log 4
  exact ⟨by simp,CrowdSharpLogFour.log_four_bracket.1⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
