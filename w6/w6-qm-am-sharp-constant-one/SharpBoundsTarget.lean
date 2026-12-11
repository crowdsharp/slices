/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-qm-am-sharp-constant-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp QM-to-AM Constant in (∑ x_i)² ≤ C · n ∑ x_i² (Exact C = 1) (`w6-qm-am-sharp-constant-one`):
    Exact optimal constant 1 in the universal n-variable QM ≥ AM inequality. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ i : Fin n, x i) ^ 2 ≤ C * (n : ℝ) * (∑ i : Fin n, (x i) ^ 2)

private theorem quadratic_mean_bound (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i)^2 ≤ (n:ℝ) * (∑ i, (x i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) x

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun n x => ?_⟩
  simpa only [one_mul] using quadratic_mean_bound n x

end SharpBounds

#print axioms SharpBounds.target_bound
