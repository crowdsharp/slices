import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b68-littlewood-lp-logconvex/ (exclude .lake/) -/


namespace SharpBounds

/-- Littlewood's `L^p` log-convexity `(∑ |x_i|^2)^2 ≤ C * (∑ |x_i|) * (∑ |x_i|^3)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ i : Fin n, |x i| ^ 2) ^ 2 ≤ C * (∑ i : Fin n, |x i|) * (∑ i : Fin n, |x i| ^ 3)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun n x => ?_⟩
  rw [one_mul]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · exact fun i _ => abs_nonneg _
  · exact fun i _ => pow_nonneg (abs_nonneg _) _
  · intro i _
    apply le_of_eq
    ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
