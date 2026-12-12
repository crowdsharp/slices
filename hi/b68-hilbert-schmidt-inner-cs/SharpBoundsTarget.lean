import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hi/b68-hilbert-schmidt-inner-cs/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 Hilbert–Schmidt Cauchy–Schwarz: `|∑ i j, A i j * B i j| ≤ C * ||A||_F * ||B||_F` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    |∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j| ≤
      C * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) *
          Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (B i j) ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro A B
  simp only [one_mul, Fin.sum_univ_two]
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
    sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
    sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
