/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b32-e-rational-enclosure-width/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Certified rational interval enclosure `[lo, hi]` (`lo, hi : ℚ`) of width `≤ W` for `Real.exp 1`. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (lo hi : ℚ), (lo : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : target_pred (1 / 1000000000) := by
  refine ⟨by norm_num, (2718281828 / 1000000000 : ℚ), (2718281829 / 1000000000 : ℚ), ?_, ?_, by norm_num⟩
  · norm_num
    linarith only [Real.exp_one_gt_d9]
  · norm_num
    linarith only [Real.exp_one_lt_d9]

#print axioms target_bound

end SharpBounds
