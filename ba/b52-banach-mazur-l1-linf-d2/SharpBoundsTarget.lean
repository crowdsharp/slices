import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ba/b52-banach-mazur-l1-linf-d2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Banach–Mazur Isometry `d_BM(ℓ_1^2, ℓ_∞^2) ≤ C` (exact `1`):
    existence of invertible `T : Matrix (Fin 2) (Fin 2) ℝ` with `‖x‖_∞ ≤ ‖T x‖_1 ≤ C ‖x‖_∞`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ T : Matrix (Fin 2) (Fin 2) ℝ, T.det ≠ 0 ∧
    ∀ x : Fin 2 → ℝ,
      let n_inf := max |x 0| |x 1|
      let n_1 := |T 0 0 * x 0 + T 0 1 * x 1| + |T 1 0 * x 0 + T 1 1 * x 1|
      n_inf ≤ n_1 ∧ n_1 ≤ C * n_inf

theorem target_bound : target_pred (1) := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/2, -1/2]
  refine ⟨T, ?_, ?_⟩
  · norm_num [T, Matrix.det_fin_two_of]
  · intro x
    suffices h : |(x 0 + x 1) / 2| + |(x 0 - x 1) / 2| = max |x 0| |x 1| by
      change max |x 0| |x 1| ≤ |(1/2:ℝ) * x 0 + (1/2:ℝ) * x 1| +
        |(1/2:ℝ)*x 0 + (-1/2:ℝ)*x 1| ∧
          |(1/2:ℝ)*x 0 + (1/2:ℝ)*x 1| + |(1/2:ℝ)*x 0 + (-1/2:ℝ)*x 1| ≤
            1 * max |x 0| |x 1|
      rw [show (1/2:ℝ)*x 0 + (1/2:ℝ)*x 1 = (x 0 + x 1)/2 by ring,
        show (1/2:ℝ)*x 0 + (-1/2:ℝ)*x 1 = (x 0 - x 1)/2 by ring, h, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
