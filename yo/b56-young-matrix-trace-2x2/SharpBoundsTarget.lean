import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under yo/b56-young-matrix-trace-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Matrix Young Trace Inequality:
    `|tr(Aᵀ B)| ≤ C · (‖A‖_F² + ‖B‖_F²)` (exact `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    |∑ i : Fin n, ∑ j : Fin n, A i j * B i j| ≤
      C * ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) + (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2))

theorem target_bound : target_pred (1/2) := by
  intro n A B
  rw [abs_le]
  have hpos :
      ∑ i : Fin n, ∑ j : Fin n, A i j * B i j ≤
        (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, (A i j)^2) + (∑ i : Fin n, ∑ j : Fin n, (B i j)^2)) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [sq_nonneg (A i j - B i j)]
  have hneg :
      ∑ i : Fin n, ∑ j : Fin n, -(A i j * B i j) ≤
        (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, (A i j)^2) + (∑ i : Fin n, ∑ j : Fin n, (B i j)^2)) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [sq_nonneg (A i j + B i j)]
  simp only [Finset.sum_neg_distrib] at hneg
  constructor <;> linarith only [hneg, hpos]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
