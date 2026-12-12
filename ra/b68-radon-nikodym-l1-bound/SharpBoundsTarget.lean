import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ra/b68-radon-nikodym-l1-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Positive measure integral ceiling `∑ w_i * |f_i| ≤ C * (∑ w_i) * M` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w f : Fin n → ℝ) (M : ℝ), (∀ i, 0 ≤ w i) → (∀ i, |f i| ≤ M) →
    ∑ i : Fin n, w i * |f i| ≤ C * (∑ i : Fin n, w i) * M

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n w f M hw hM
  rw [one_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (hw i)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
