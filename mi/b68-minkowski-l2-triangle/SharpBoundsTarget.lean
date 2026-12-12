import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mi/b68-minkowski-l2-triangle/ (exclude .lake/) -/


namespace SharpBounds

/-- Discrete Minkowski L² triangle inequality on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x y : Fin n → ℝ),
    Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2) ≤
      C * (Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n x y
  rw [one_mul]
  have hx : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hy : 0 ≤ ∑ i : Fin n, y i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have he :
      (∑ i : Fin n, (x i + y i) ^ 2) =
        (∑ i : Fin n, x i ^ 2) + 2 * (∑ i : Fin n, x i * y i) + (∑ i : Fin n, y i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [he]
  nlinarith only [hh, Real.sq_sqrt hx, Real.sq_sqrt hy]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
