/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-parallelogram-law-coeff-two/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Euclidean Parallelogram Law Multiplier (‖u+v‖² + ‖u−v‖² = C · (‖u‖² + ‖v‖²), C = 2) (`w6-parallelogram-law-coeff-two`):
    Exact constant 2 in the Jordan–von Neumann parallelogram law for every dimension n. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℝ),
    C * ((∑ i : Fin n, (u i) ^ 2) + (∑ i : Fin n, (v i) ^ 2)) ≤
      (∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2)

private theorem parallelogram (n : ℕ) (u v : Fin n → ℝ) :
    (∑ i : Fin n, (u i + v i) ^ 2) + (∑ i : Fin n, (u i - v i) ^ 2) =
      2 * (∑ i : Fin n, (u i) ^ 2) + 2 * (∑ i : Fin n, (v i) ^ 2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, ?_⟩
  intro n u v
  rw [parallelogram n u v, mul_add]

#print axioms target_bound

end SharpBounds
