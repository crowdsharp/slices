import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ll/b66-lll-lovasz-factor-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- Core LLL Lovász inequality at `δ = 3/4`: `|μ| ≤ 1/2 ∧ (3/4)*b1 ≤ μ^2*b1 + b2s → b1 ≤ C * b2s` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ mu b1 b2s : ℝ, 0 ≤ b1 → 0 ≤ b2s → |mu| ≤ (1 : ℝ)/2 →
    (3 : ℝ)/4 * b1 ≤ mu ^ 2 * b1 + b2s → b1 ≤ C * b2s

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro mu b1 b2s h1 _ habs h
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  have hl' : 0 ≤ mu + 1 / 2 := by linarith
  have hu' : 0 ≤ 1 / 2 - mu := by linarith
  have hmu : mu ^ 2 ≤ (1 : ℝ) / 4 := by
    nlinarith [mul_nonneg hl' hu']
  linarith [mul_le_mul_of_nonneg_right hmu h1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
