import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under to/b68-total-variation-signed-measure/ (exclude .lake/) -/


namespace SharpBounds

/-- Total variation triangle inequality for discrete signed measures on `Fin n` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (mu nu : Fin n → ℝ),
    ∑ i : Fin n, |mu i + nu i| ≤ C * ((∑ i : Fin n, |mu i|) + (∑ i : Fin n, |nu i|))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n mu nu
  rw [one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
