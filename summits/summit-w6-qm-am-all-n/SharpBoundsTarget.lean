/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-qm-am-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-qm-am-all-n/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Quadratic-Mean ≥ Arithmetic-Mean Inequality ((∑_{i=1}^n x_i)² ≤ n ∑_{i=1}^n x_i² for All n ∈ ℕ) (`summit-w6-qm-am-all-n`):
    Sharp ℓ¹-to-ℓ² Cauchy–Schwarz specialization (∑ x_i)² ≤ n ∑ x_i², proving QM ≥ AM with exact variance slack n ∑ x_i² − (∑ x_i)² = ½ ∑_{i,j} (x_i − x_j)² ≥ 0. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-qm-am-all-n/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, (x i) ^ 2)

private theorem quadratic_mean_bound (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i)^2 ≤ (n:ℝ) * (∑ i, (x i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) x

theorem target_theorem : target_conjecture  := by
  exact quadratic_mean_bound

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
