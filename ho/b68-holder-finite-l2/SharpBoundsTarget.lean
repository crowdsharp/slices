import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b68-holder-finite-l2/ (exclude .lake/) -/


namespace SharpBounds

/-- Finite-dimensional Cauchy–Schwarz inequality on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x y : Fin n → ℝ),
    (∑ i : Fin n, x i * y i) ^ 2 ≤ C * (∑ i : Fin n, (x i) ^ 2) * (∑ i : Fin n, (y i) ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n x y
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
