/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ln/b32-ln3-rational-enclosure-width/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Certified rational interval enclosure `[lo, hi]` (`lo, hi : ℚ`) of width `≤ W` for `Real.log 3`. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (lo hi : ℚ), (lo : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : target_pred (1 / 1000000000) := by
  refine ⟨by norm_num, (1098612288 / 1000000000 : ℚ), (1098612289 / 1000000000 : ℚ), ?_, ?_, by norm_num⟩
  · norm_num
    linarith only [Real.log_three_gt_d9]
  · norm_num
    linarith only [Real.log_three_lt_d9]

#print axioms target_bound

end SharpBounds
