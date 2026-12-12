import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fr/b68-frobenius-submultiplicative-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 Frobenius norm submultiplicativity `||A*B||_F^2 ≤ C * ||A||_F^2 * ||B||_F^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2, ((A * B) i j) ^ 2) ≤
      C * (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) * (∑ i : Fin 2, ∑ j : Fin 2, (B i j) ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro A B
  have h (i j : Fin 2) :
      ((A * B) i j) ^ 2 ≤ (A i 0 ^ 2 + A i 1 ^ 2) * (B 0 j ^ 2 + B 1 j ^ 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith only [sq_nonneg (A i 0 * B 1 j - A i 1 * B 0 j)]
  have hs := add_le_add (add_le_add (h 0 0) (h 0 1)) (add_le_add (h 1 0) (h 1 1))
  simp only [Fin.sum_univ_two, one_mul]
  exact hs.trans_eq (by ring)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
