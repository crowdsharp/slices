import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.EulerEqualTwoFourthPowersMinMaxBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : EulerEqualTwoFourthPowersMinMaxBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/euler-equal-two-fourth-powers-min-max/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Euler's Degree-4 Boundary Theorem: Smallest Maximum Entry in Distinct Positive Equal Sums of Two Fourth Powers a⁴ + b⁴ = c⁴ + d⁴ (C = 158) (`euler-equal-two-fourth-powers-min-max`):
    Exact minimum largest term C = 158 in a non-trivial positive integer solution to a^4 + b^4 = c^4 + d^4. -/
def EulerEqualTwoFourthPowersMinMaxBound (C : ℝ) : Prop :=
  158 ≤ C ∧
  ∃ a b c d : ℕ,
    1 ≤ a ∧ a ≤ b ∧ 1 ≤ c ∧ c ≤ d ∧ (a ≠ c ∨ b ≠ d) ∧
    (max b d : ℝ) ≤ C ∧
    a ^ 4 + b ^ 4 = c ^ 4 + d ^ 4

theorem target_bound : EulerEqualTwoFourthPowersMinMaxBound (158) := by
  refine ⟨le_rfl, 59, 158, 133, 134, by decide, by decide, by decide, by decide, Or.inl (by decide), ?_, by decide⟩
  norm_num [max_def]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
