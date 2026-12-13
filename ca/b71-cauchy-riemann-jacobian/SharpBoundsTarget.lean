import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b71-cauchy-riemann-jacobian/ (exclude .lake/) -/


namespace SharpBounds

/-- Cauchy–Riemann Jacobian positivity: `ux = vy ∧ uy = -vx → C ≤ ux * vy - uy * vx` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (ux vx : ℝ),
    let J : Matrix (Fin 2) (Fin 2) ℝ := ![![ux, -vx], ![vx, ux]]
    C ≤ J.det

theorem target_bound : target_pred (0) := by
  intro ux vx
  have hv : (0 : ℝ) ≤ Matrix.det !![ux, -vx; vx, ux] := by
    rw [Matrix.det_fin_two_of]
    nlinarith [sq_nonneg ux, sq_nonneg vx]
  exact hv

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
