import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bo/b56-bottcher-wenzel-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Böttcher–Wenzel Commutator Inequality (`2×2`):
    `‖A B - B A‖_F² ≤ C · ‖A‖_F² · ‖B‖_F²` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2, ((A * B - B * A) i j) ^ 2) ≤
      C * (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) * (∑ i : Fin 2, ∑ j : Fin 2, (B i j) ^ 2)

theorem target_bound : target_pred (2) := by
  intro A B
  let a := A 0 0 - A 1 1
  let b := A 0 1 + A 1 0
  let c := A 0 1 - A 1 0
  let t := A 0 0 + A 1 1
  let x := B 0 0 - B 1 1
  let y := B 0 1 + B 1 0
  let z := B 0 1 - B 1 0
  let u := B 0 0 + B 1 1
  rw [← sub_nonneg]
  calc
    _ = ((a * x + b * y + c * z)^2 + t^2 * (x^2 + y^2 + z^2 + u^2) +
        (a^2 + b^2 + c^2) * u^2) / 2 := by
      simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, a, b, c, t, x, y, z, u]
      ring
    _ ≥ 0 := by positivity

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
