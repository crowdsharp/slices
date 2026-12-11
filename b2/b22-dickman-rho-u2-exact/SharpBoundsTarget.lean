import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22DickmanRhoU2ExactBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22DickmanRhoU2ExactBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b22-dickman-rho-u2-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Dickman's value `ρ(2) = 1 - Real.log 2` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B22DickmanRhoU2ExactBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ 1 - Real.log 2 ∧ 1 - Real.log 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B22DickmanRhoU2ExactBound (1/1000000000) := by
  refine ⟨306852819 / 1000000000, 306852820 / 1000000000, ?_, ?_, ?_⟩
  · push_cast
    linarith only [Real.log_two_lt_d9]
  · push_cast
    linarith only [Real.log_two_gt_d9]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
