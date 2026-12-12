import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under do/b68-dominated-convergence-finite/ (exclude .lake/) -/


namespace SharpBounds

/-- Pointwise domination implies integral domination `|∑ f_i| ≤ C * ∑ g_i` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (f g : Fin n → ℝ), (∀ i, |f i| ≤ g i) →
    |∑ i : Fin n, f i| ≤ C * ∑ i : Fin n, g i

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n f g h
  rw [one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
