import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b68-bessel-l2-projection-drop/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Orthogonal complement contraction on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n m : ℕ) (x : Fin n → ℝ),
    Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.1), (x i) ^ 2) ≤
      C * Real.sqrt (∑ i : Fin n, (x i) ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n m x
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
