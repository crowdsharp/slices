import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Airtight Mathlib-bound spec for lattice sphere-packing density `Δ_24 ≥ C`:
    existence of a full-rank lattice `B` in `ℝ^24` with minimum nonzero norm squared `≥ 4 r²`
    whose packing density `(Real.pi ^ 12 / 479001600) · r^24 / |det B|` is at least `C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (B : Matrix (Fin 24) (Fin 24) ℝ) (r : ℝ),
    0 < r ∧ B.det ≠ 0 ∧
    C * |B.det| ≤ (Real.pi ^ 12 / 479001600) * r ^ 24 ∧
    ∀ z : Fin 24 → ℤ, z ≠ 0 →
      4 * r ^ 2 ≤ ∑ i : Fin 24, (∑ j : Fin 24, B i j * (z j : ℝ)) ^ 2

end SharpBounds

namespace SharpBounds
open Matrix

private def H : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, -3], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 1], ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 1], ![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 1], ![0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def J : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, -3], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def T : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, -3], ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 1, 2, 2, 1, 1, 1, -1], ![0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, -1], ![0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2, 0, 2, 0, -1], ![0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, -1], ![0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1], ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 1, 1, 2, 1, 1, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 2, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 1, 0, 1, 2, 2, 1, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 1, 2, 2, 1, 1, 1, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

private def tab : Fin 3 → Fin 16 → Fin 24 → ℤ := ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], ![0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1], ![1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], ![1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1]]]
private def idx (g : Fin 3) (l : Fin 4) : Fin 24 := ⟨12+4*g.val+l.val, by omega⟩
private def bit (m : Fin 16) (l : Fin 4) : ℤ := ((m.val / 2^l.val % 2 : ℕ) : ℤ)
private def par (a b c : Fin 16) (k : Fin 24) := (tab 0 a k + tab 1 b k + tab 2 c k)%2
private def wt (a b c : Fin 16) := ∑ k, par a b c k

private theorem weight_0_0 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 0 c := by decide
private theorem weight_0_1 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 1 c := by decide
private theorem weight_0_2 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 2 c := by decide
private theorem weight_0_3 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 3 c := by decide
private theorem weight_0_4 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 4 c := by decide
private theorem weight_0_5 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 5 c := by decide
private theorem weight_0_6 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 6 c := by decide
private theorem weight_0_7 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 7 c := by decide
private theorem weight_0_8 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 8 c := by decide
private theorem weight_0_9 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 9 c := by decide
private theorem weight_0_10 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 10 c := by decide
private theorem weight_0_11 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 11 c := by decide
private theorem weight_0_12 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 12 c := by decide
private theorem weight_0_13 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 13 c := by decide
private theorem weight_0_14 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 14 c := by decide
private theorem weight_0_15 : ∀ c : Fin 16, (0 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 0 15 c := by decide
private theorem weight_1_0 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 0 c := by decide
private theorem weight_1_1 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 1 c := by decide
private theorem weight_1_2 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 2 c := by decide
private theorem weight_1_3 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 3 c := by decide
private theorem weight_1_4 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 4 c := by decide
private theorem weight_1_5 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 5 c := by decide
private theorem weight_1_6 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 6 c := by decide
private theorem weight_1_7 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 7 c := by decide
private theorem weight_1_8 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 8 c := by decide
private theorem weight_1_9 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 9 c := by decide
private theorem weight_1_10 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 10 c := by decide
private theorem weight_1_11 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 11 c := by decide
private theorem weight_1_12 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 12 c := by decide
private theorem weight_1_13 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 13 c := by decide
private theorem weight_1_14 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 14 c := by decide
private theorem weight_1_15 : ∀ c : Fin 16, (1 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 1 15 c := by decide
private theorem weight_2_0 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 0 c := by decide
private theorem weight_2_1 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 1 c := by decide
private theorem weight_2_2 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 2 c := by decide
private theorem weight_2_3 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 3 c := by decide
private theorem weight_2_4 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 4 c := by decide
private theorem weight_2_5 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 5 c := by decide
private theorem weight_2_6 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 6 c := by decide
private theorem weight_2_7 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 7 c := by decide
private theorem weight_2_8 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 8 c := by decide
private theorem weight_2_9 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 9 c := by decide
private theorem weight_2_10 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 10 c := by decide
private theorem weight_2_11 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 11 c := by decide
private theorem weight_2_12 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 12 c := by decide
private theorem weight_2_13 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 13 c := by decide
private theorem weight_2_14 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 14 c := by decide
private theorem weight_2_15 : ∀ c : Fin 16, (2 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 2 15 c := by decide
private theorem weight_3_0 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 0 c := by decide
private theorem weight_3_1 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 1 c := by decide
private theorem weight_3_2 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 2 c := by decide
private theorem weight_3_3 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 3 c := by decide
private theorem weight_3_4 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 4 c := by decide
private theorem weight_3_5 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 5 c := by decide
private theorem weight_3_6 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 6 c := by decide
private theorem weight_3_7 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 7 c := by decide
private theorem weight_3_8 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 8 c := by decide
private theorem weight_3_9 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 9 c := by decide
private theorem weight_3_10 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 10 c := by decide
private theorem weight_3_11 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 11 c := by decide
private theorem weight_3_12 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 12 c := by decide
private theorem weight_3_13 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 13 c := by decide
private theorem weight_3_14 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 14 c := by decide
private theorem weight_3_15 : ∀ c : Fin 16, (3 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 3 15 c := by decide
private theorem weight_4_0 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 0 c := by decide
private theorem weight_4_1 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 1 c := by decide
private theorem weight_4_2 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 2 c := by decide
private theorem weight_4_3 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 3 c := by decide
private theorem weight_4_4 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 4 c := by decide
private theorem weight_4_5 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 5 c := by decide
private theorem weight_4_6 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 6 c := by decide
private theorem weight_4_7 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 7 c := by decide
private theorem weight_4_8 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 8 c := by decide
private theorem weight_4_9 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 9 c := by decide
private theorem weight_4_10 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 10 c := by decide
private theorem weight_4_11 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 11 c := by decide
private theorem weight_4_12 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 12 c := by decide
private theorem weight_4_13 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 13 c := by decide
private theorem weight_4_14 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 14 c := by decide
private theorem weight_4_15 : ∀ c : Fin 16, (4 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 4 15 c := by decide
private theorem weight_5_0 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 0 c := by decide
private theorem weight_5_1 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 1 c := by decide
private theorem weight_5_2 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 2 c := by decide
private theorem weight_5_3 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 3 c := by decide
private theorem weight_5_4 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 4 c := by decide
private theorem weight_5_5 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 5 c := by decide
private theorem weight_5_6 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 6 c := by decide
private theorem weight_5_7 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 7 c := by decide
private theorem weight_5_8 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 8 c := by decide
private theorem weight_5_9 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 9 c := by decide
private theorem weight_5_10 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 10 c := by decide
private theorem weight_5_11 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 11 c := by decide
private theorem weight_5_12 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 12 c := by decide
private theorem weight_5_13 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 13 c := by decide
private theorem weight_5_14 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 14 c := by decide
private theorem weight_5_15 : ∀ c : Fin 16, (5 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 5 15 c := by decide
private theorem weight_6_0 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 0 c := by decide
private theorem weight_6_1 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 1 c := by decide
private theorem weight_6_2 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 2 c := by decide
private theorem weight_6_3 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 3 c := by decide
private theorem weight_6_4 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 4 c := by decide
private theorem weight_6_5 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 5 c := by decide
private theorem weight_6_6 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 6 c := by decide
private theorem weight_6_7 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 7 c := by decide
private theorem weight_6_8 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 8 c := by decide
private theorem weight_6_9 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 9 c := by decide
private theorem weight_6_10 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 10 c := by decide
private theorem weight_6_11 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 11 c := by decide
private theorem weight_6_12 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 12 c := by decide
private theorem weight_6_13 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 13 c := by decide
private theorem weight_6_14 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 14 c := by decide
private theorem weight_6_15 : ∀ c : Fin 16, (6 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 6 15 c := by decide
private theorem weight_7_0 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 0 c := by decide
private theorem weight_7_1 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 1 c := by decide
private theorem weight_7_2 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 2 c := by decide
private theorem weight_7_3 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 3 c := by decide
private theorem weight_7_4 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 4 c := by decide
private theorem weight_7_5 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 5 c := by decide
private theorem weight_7_6 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 6 c := by decide
private theorem weight_7_7 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 7 c := by decide
private theorem weight_7_8 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 8 c := by decide
private theorem weight_7_9 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 9 c := by decide
private theorem weight_7_10 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 10 c := by decide
private theorem weight_7_11 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 11 c := by decide
private theorem weight_7_12 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 12 c := by decide
private theorem weight_7_13 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 13 c := by decide
private theorem weight_7_14 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 14 c := by decide
private theorem weight_7_15 : ∀ c : Fin 16, (7 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 7 15 c := by decide
private theorem weight_8_0 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 0 c := by decide
private theorem weight_8_1 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 1 c := by decide
private theorem weight_8_2 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 2 c := by decide
private theorem weight_8_3 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 3 c := by decide
private theorem weight_8_4 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 4 c := by decide
private theorem weight_8_5 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 5 c := by decide
private theorem weight_8_6 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 6 c := by decide
private theorem weight_8_7 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 7 c := by decide
private theorem weight_8_8 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 8 c := by decide
private theorem weight_8_9 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 9 c := by decide
private theorem weight_8_10 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 10 c := by decide
private theorem weight_8_11 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 11 c := by decide
private theorem weight_8_12 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 12 c := by decide
private theorem weight_8_13 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 13 c := by decide
private theorem weight_8_14 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 14 c := by decide
private theorem weight_8_15 : ∀ c : Fin 16, (8 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 8 15 c := by decide
private theorem weight_9_0 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 0 c := by decide
private theorem weight_9_1 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 1 c := by decide
private theorem weight_9_2 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 2 c := by decide
private theorem weight_9_3 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 3 c := by decide
private theorem weight_9_4 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 4 c := by decide
private theorem weight_9_5 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 5 c := by decide
private theorem weight_9_6 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 6 c := by decide
private theorem weight_9_7 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 7 c := by decide
private theorem weight_9_8 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 8 c := by decide
private theorem weight_9_9 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 9 c := by decide
private theorem weight_9_10 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 10 c := by decide
private theorem weight_9_11 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 11 c := by decide
private theorem weight_9_12 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 12 c := by decide
private theorem weight_9_13 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 13 c := by decide
private theorem weight_9_14 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 14 c := by decide
private theorem weight_9_15 : ∀ c : Fin 16, (9 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 9 15 c := by decide
private theorem weight_10_0 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 0 c := by decide
private theorem weight_10_1 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 1 c := by decide
private theorem weight_10_2 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 2 c := by decide
private theorem weight_10_3 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 3 c := by decide
private theorem weight_10_4 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 4 c := by decide
private theorem weight_10_5 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 5 c := by decide
private theorem weight_10_6 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 6 c := by decide
private theorem weight_10_7 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 7 c := by decide
private theorem weight_10_8 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 8 c := by decide
private theorem weight_10_9 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 9 c := by decide
private theorem weight_10_10 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 10 c := by decide
private theorem weight_10_11 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 11 c := by decide
private theorem weight_10_12 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 12 c := by decide
private theorem weight_10_13 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 13 c := by decide
private theorem weight_10_14 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 14 c := by decide
private theorem weight_10_15 : ∀ c : Fin 16, (10 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 10 15 c := by decide
private theorem weight_11_0 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 0 c := by decide
private theorem weight_11_1 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 1 c := by decide
private theorem weight_11_2 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 2 c := by decide
private theorem weight_11_3 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 3 c := by decide
private theorem weight_11_4 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 4 c := by decide
private theorem weight_11_5 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 5 c := by decide
private theorem weight_11_6 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 6 c := by decide
private theorem weight_11_7 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 7 c := by decide
private theorem weight_11_8 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 8 c := by decide
private theorem weight_11_9 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 9 c := by decide
private theorem weight_11_10 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 10 c := by decide
private theorem weight_11_11 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 11 c := by decide
private theorem weight_11_12 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 12 c := by decide
private theorem weight_11_13 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 13 c := by decide
private theorem weight_11_14 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 14 c := by decide
private theorem weight_11_15 : ∀ c : Fin 16, (11 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 11 15 c := by decide
private theorem weight_12_0 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 0 c := by decide
private theorem weight_12_1 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 1 c := by decide
private theorem weight_12_2 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 2 c := by decide
private theorem weight_12_3 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 3 c := by decide
private theorem weight_12_4 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 4 c := by decide
private theorem weight_12_5 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 5 c := by decide
private theorem weight_12_6 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 6 c := by decide
private theorem weight_12_7 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 7 c := by decide
private theorem weight_12_8 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 8 c := by decide
private theorem weight_12_9 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 9 c := by decide
private theorem weight_12_10 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 10 c := by decide
private theorem weight_12_11 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 11 c := by decide
private theorem weight_12_12 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 12 c := by decide
private theorem weight_12_13 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 13 c := by decide
private theorem weight_12_14 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 14 c := by decide
private theorem weight_12_15 : ∀ c : Fin 16, (12 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 12 15 c := by decide
private theorem weight_13_0 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 0 c := by decide
private theorem weight_13_1 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 1 c := by decide
private theorem weight_13_2 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 2 c := by decide
private theorem weight_13_3 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 3 c := by decide
private theorem weight_13_4 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 4 c := by decide
private theorem weight_13_5 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 5 c := by decide
private theorem weight_13_6 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 6 c := by decide
private theorem weight_13_7 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 7 c := by decide
private theorem weight_13_8 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 8 c := by decide
private theorem weight_13_9 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 9 c := by decide
private theorem weight_13_10 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 10 c := by decide
private theorem weight_13_11 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 11 c := by decide
private theorem weight_13_12 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 12 c := by decide
private theorem weight_13_13 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 13 c := by decide
private theorem weight_13_14 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 14 c := by decide
private theorem weight_13_15 : ∀ c : Fin 16, (13 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 13 15 c := by decide
private theorem weight_14_0 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 0 c := by decide
private theorem weight_14_1 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 1 c := by decide
private theorem weight_14_2 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 2 c := by decide
private theorem weight_14_3 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 3 c := by decide
private theorem weight_14_4 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 4 c := by decide
private theorem weight_14_5 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 5 c := by decide
private theorem weight_14_6 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 6 c := by decide
private theorem weight_14_7 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 7 c := by decide
private theorem weight_14_8 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 8 c := by decide
private theorem weight_14_9 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 9 c := by decide
private theorem weight_14_10 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 10 c := by decide
private theorem weight_14_11 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 11 c := by decide
private theorem weight_14_12 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 12 c := by decide
private theorem weight_14_13 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 13 c := by decide
private theorem weight_14_14 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 14 c := by decide
private theorem weight_14_15 : ∀ c : Fin 16, (14 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 14 15 c := by decide
private theorem weight_15_0 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (0:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 0 c := by decide
private theorem weight_15_1 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (1:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 1 c := by decide
private theorem weight_15_2 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (2:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 2 c := by decide
private theorem weight_15_3 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (3:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 3 c := by decide
private theorem weight_15_4 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (4:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 4 c := by decide
private theorem weight_15_5 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (5:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 5 c := by decide
private theorem weight_15_6 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (6:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 6 c := by decide
private theorem weight_15_7 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (7:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 7 c := by decide
private theorem weight_15_8 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (8:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 8 c := by decide
private theorem weight_15_9 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (9:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 9 c := by decide
private theorem weight_15_10 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (10:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 10 c := by decide
private theorem weight_15_11 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (11:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 11 c := by decide
private theorem weight_15_12 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (12:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 12 c := by decide
private theorem weight_15_13 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (13:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 13 c := by decide
private theorem weight_15_14 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (14:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 14 c := by decide
private theorem weight_15_15 : ∀ c : Fin 16, (15 : Fin 16) = 0 ∧ (15:Fin 16) = 0 ∧ c = 0 ∨ 8 ≤ wt 15 15 c := by decide
private theorem weight (a b c : Fin 16) : a=0 ∧ b=0 ∧ c=0 ∨ 8 ≤ wt a b c := by
  fin_cases a <;> fin_cases b
  · exact weight_0_0 c
  · exact weight_0_1 c
  · exact weight_0_2 c
  · exact weight_0_3 c
  · exact weight_0_4 c
  · exact weight_0_5 c
  · exact weight_0_6 c
  · exact weight_0_7 c
  · exact weight_0_8 c
  · exact weight_0_9 c
  · exact weight_0_10 c
  · exact weight_0_11 c
  · exact weight_0_12 c
  · exact weight_0_13 c
  · exact weight_0_14 c
  · exact weight_0_15 c
  · exact weight_1_0 c
  · exact weight_1_1 c
  · exact weight_1_2 c
  · exact weight_1_3 c
  · exact weight_1_4 c
  · exact weight_1_5 c
  · exact weight_1_6 c
  · exact weight_1_7 c
  · exact weight_1_8 c
  · exact weight_1_9 c
  · exact weight_1_10 c
  · exact weight_1_11 c
  · exact weight_1_12 c
  · exact weight_1_13 c
  · exact weight_1_14 c
  · exact weight_1_15 c
  · exact weight_2_0 c
  · exact weight_2_1 c
  · exact weight_2_2 c
  · exact weight_2_3 c
  · exact weight_2_4 c
  · exact weight_2_5 c
  · exact weight_2_6 c
  · exact weight_2_7 c
  · exact weight_2_8 c
  · exact weight_2_9 c
  · exact weight_2_10 c
  · exact weight_2_11 c
  · exact weight_2_12 c
  · exact weight_2_13 c
  · exact weight_2_14 c
  · exact weight_2_15 c
  · exact weight_3_0 c
  · exact weight_3_1 c
  · exact weight_3_2 c
  · exact weight_3_3 c
  · exact weight_3_4 c
  · exact weight_3_5 c
  · exact weight_3_6 c
  · exact weight_3_7 c
  · exact weight_3_8 c
  · exact weight_3_9 c
  · exact weight_3_10 c
  · exact weight_3_11 c
  · exact weight_3_12 c
  · exact weight_3_13 c
  · exact weight_3_14 c
  · exact weight_3_15 c
  · exact weight_4_0 c
  · exact weight_4_1 c
  · exact weight_4_2 c
  · exact weight_4_3 c
  · exact weight_4_4 c
  · exact weight_4_5 c
  · exact weight_4_6 c
  · exact weight_4_7 c
  · exact weight_4_8 c
  · exact weight_4_9 c
  · exact weight_4_10 c
  · exact weight_4_11 c
  · exact weight_4_12 c
  · exact weight_4_13 c
  · exact weight_4_14 c
  · exact weight_4_15 c
  · exact weight_5_0 c
  · exact weight_5_1 c
  · exact weight_5_2 c
  · exact weight_5_3 c
  · exact weight_5_4 c
  · exact weight_5_5 c
  · exact weight_5_6 c
  · exact weight_5_7 c
  · exact weight_5_8 c
  · exact weight_5_9 c
  · exact weight_5_10 c
  · exact weight_5_11 c
  · exact weight_5_12 c
  · exact weight_5_13 c
  · exact weight_5_14 c
  · exact weight_5_15 c
  · exact weight_6_0 c
  · exact weight_6_1 c
  · exact weight_6_2 c
  · exact weight_6_3 c
  · exact weight_6_4 c
  · exact weight_6_5 c
  · exact weight_6_6 c
  · exact weight_6_7 c
  · exact weight_6_8 c
  · exact weight_6_9 c
  · exact weight_6_10 c
  · exact weight_6_11 c
  · exact weight_6_12 c
  · exact weight_6_13 c
  · exact weight_6_14 c
  · exact weight_6_15 c
  · exact weight_7_0 c
  · exact weight_7_1 c
  · exact weight_7_2 c
  · exact weight_7_3 c
  · exact weight_7_4 c
  · exact weight_7_5 c
  · exact weight_7_6 c
  · exact weight_7_7 c
  · exact weight_7_8 c
  · exact weight_7_9 c
  · exact weight_7_10 c
  · exact weight_7_11 c
  · exact weight_7_12 c
  · exact weight_7_13 c
  · exact weight_7_14 c
  · exact weight_7_15 c
  · exact weight_8_0 c
  · exact weight_8_1 c
  · exact weight_8_2 c
  · exact weight_8_3 c
  · exact weight_8_4 c
  · exact weight_8_5 c
  · exact weight_8_6 c
  · exact weight_8_7 c
  · exact weight_8_8 c
  · exact weight_8_9 c
  · exact weight_8_10 c
  · exact weight_8_11 c
  · exact weight_8_12 c
  · exact weight_8_13 c
  · exact weight_8_14 c
  · exact weight_8_15 c
  · exact weight_9_0 c
  · exact weight_9_1 c
  · exact weight_9_2 c
  · exact weight_9_3 c
  · exact weight_9_4 c
  · exact weight_9_5 c
  · exact weight_9_6 c
  · exact weight_9_7 c
  · exact weight_9_8 c
  · exact weight_9_9 c
  · exact weight_9_10 c
  · exact weight_9_11 c
  · exact weight_9_12 c
  · exact weight_9_13 c
  · exact weight_9_14 c
  · exact weight_9_15 c
  · exact weight_10_0 c
  · exact weight_10_1 c
  · exact weight_10_2 c
  · exact weight_10_3 c
  · exact weight_10_4 c
  · exact weight_10_5 c
  · exact weight_10_6 c
  · exact weight_10_7 c
  · exact weight_10_8 c
  · exact weight_10_9 c
  · exact weight_10_10 c
  · exact weight_10_11 c
  · exact weight_10_12 c
  · exact weight_10_13 c
  · exact weight_10_14 c
  · exact weight_10_15 c
  · exact weight_11_0 c
  · exact weight_11_1 c
  · exact weight_11_2 c
  · exact weight_11_3 c
  · exact weight_11_4 c
  · exact weight_11_5 c
  · exact weight_11_6 c
  · exact weight_11_7 c
  · exact weight_11_8 c
  · exact weight_11_9 c
  · exact weight_11_10 c
  · exact weight_11_11 c
  · exact weight_11_12 c
  · exact weight_11_13 c
  · exact weight_11_14 c
  · exact weight_11_15 c
  · exact weight_12_0 c
  · exact weight_12_1 c
  · exact weight_12_2 c
  · exact weight_12_3 c
  · exact weight_12_4 c
  · exact weight_12_5 c
  · exact weight_12_6 c
  · exact weight_12_7 c
  · exact weight_12_8 c
  · exact weight_12_9 c
  · exact weight_12_10 c
  · exact weight_12_11 c
  · exact weight_12_12 c
  · exact weight_12_13 c
  · exact weight_12_14 c
  · exact weight_12_15 c
  · exact weight_13_0 c
  · exact weight_13_1 c
  · exact weight_13_2 c
  · exact weight_13_3 c
  · exact weight_13_4 c
  · exact weight_13_5 c
  · exact weight_13_6 c
  · exact weight_13_7 c
  · exact weight_13_8 c
  · exact weight_13_9 c
  · exact weight_13_10 c
  · exact weight_13_11 c
  · exact weight_13_12 c
  · exact weight_13_13 c
  · exact weight_13_14 c
  · exact weight_13_15 c
  · exact weight_14_0 c
  · exact weight_14_1 c
  · exact weight_14_2 c
  · exact weight_14_3 c
  · exact weight_14_4 c
  · exact weight_14_5 c
  · exact weight_14_6 c
  · exact weight_14_7 c
  · exact weight_14_8 c
  · exact weight_14_9 c
  · exact weight_14_10 c
  · exact weight_14_11 c
  · exact weight_14_12 c
  · exact weight_14_13 c
  · exact weight_14_14 c
  · exact weight_14_15 c
  · exact weight_15_0 c
  · exact weight_15_1 c
  · exact weight_15_2 c
  · exact weight_15_3 c
  · exact weight_15_4 c
  · exact weight_15_5 c
  · exact weight_15_6 c
  · exact weight_15_7 c
  · exact weight_15_8 c
  · exact weight_15_9 c
  · exact weight_15_10 c
  · exact weight_15_11 c
  · exact weight_15_12 c
  · exact weight_15_13 c
  · exact weight_15_14 c
  · exact weight_15_15 c

private theorem pack (f : Fin 4 → ℤ) : ∃ m : Fin 16, ∀ l, bit m l = f l % 2 := by
  let u (l : Fin 4) := (f l % 2).toNat
  have ht (l : Fin 4) : (u l : ℤ) = f l % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hl (l : Fin 4) : u l ≤ 1 := by have := ht l; omega
  refine ⟨⟨u 0 + 2*u 1 + 4*u 2 + 8*u 3, by have := hl 0; have := hl 1; have := hl 2; have := hl 3; omega⟩,?_⟩
  intro l
  rw [← ht l]
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
  fin_cases l <;> simp [bit] <;> omega

private theorem repr (x : Fin 24 → ℤ) : ∃ a b c : Fin 16, ∀ k, (J.mulVec x k)%2 = par a b c k := by
  obtain ⟨a,ha⟩ := pack (fun l => x (idx 0 l))
  obtain ⟨b,hb⟩ := pack (fun l => x (idx 1 l))
  obtain ⟨c,hc⟩ := pack (fun l => x (idx 2 l))
  refine ⟨a,b,c,?_⟩
  intro k
  let head := ∑ l : Fin 12, J k (Fin.castLE (by decide) l)*x (Fin.castLE (by decide) l)
  let part (g : Fin 3) := ∑ l, J k (idx g l)*x (idx g l)
  have decomp : J.mulVec x k = head + part 0 + part 1 + part 2 := by
    change (∑ j, J k j*x j) = _
    simp [head,part,Fin.sum_univ_succ] <;> ring_nf <;> rfl
  have ev : ∀ (k : Fin 24) (l : Fin 12), 2 ∣ J k (Fin.castLE (by decide) l) := by decide
  have hhead : head ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (ev k l) _)
  have tabs : ∀ (g : Fin 3) (m : Fin 16) (k : Fin 24), (∑ l, J k (idx g l)*bit m l)%2 = tab g m k := by decide
  have chunk (g : Fin 3) (m : Fin 16) (hm : ∀ l, bit m l = x (idx g l)%2) : part g ≡ tab g m k [ZMOD 2] := by
    rw [← tabs g m k]
    have h : part g ≡ ∑ l, J k (idx g l)*bit m l [ZMOD 2] := by
      apply Int.ModEq.sum
      intro l _
      apply Int.ModEq.mul_left
      rw [hm]
      simp [Int.ModEq]
    simpa [Int.ModEq] using h
  have h := ((hhead.add (chunk 0 a ha)).add (chunk 1 b hb)).add (chunk 2 c hc)
  simpa only [decomp,par,Int.ModEq,zero_add] using h

private theorem detH : H.det = 68719476736 := by
  have tri (i j : Fin 24) : i ≤ j ∨ H i j=0 := by fin_cases i <;> fin_cases j <;> decide
  rw [Matrix.det_of_isUpperTriangular (show H.IsUpperTriangular from fun i j h => (tri i j).resolve_left (not_le.mpr h))]
  decide

private theorem norm_div (z : Fin 24 → ℤ) : 16 ∣ ∑ k, (H.mulVec z k)^2 := by
  have entries : ∀ i j, (H.transpose * H) i j = ((8:ℤ) • (T+T.transpose)) i j := by decide
  have hg := Matrix.ext (M:=H.transpose*H) (N:=(8:ℤ) • (T+T.transpose)) entries
  refine ⟨dotProduct z (T.mulVec z),?_⟩
  change (∑ k, (H.mulVec z k)^2) = _
  simp only [sq]
  change dotProduct (H.mulVec z) (H.mulVec z) = _
  rw [← Matrix.dotProduct_transpose_mulVec H z (H.mulVec z),Matrix.mulVec_mulVec,hg,
    Matrix.smul_mulVec, dotProduct_smul,Matrix.add_mulVec,dotProduct_add,Matrix.dotProduct_transpose_mulVec]
  simp only [smul_eq_mul]
  ring

private theorem checker : ∀ (d : ℕ) (z : Fin d → ℤ),
    z ≠ 0 → Even (∑ i : Fin d, z i) →
    (2 : ℤ) ≤ ∑ i : Fin d, (z i) ^ 2 := by
  intro d z hz he
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! ha
    exact hz (funext ha)
  have hp : 0 < ∑ k, (z k)^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i))
  have hd : 2 ∣ ∑ k, ((z k)^2-z k) := Finset.dvd_sum fun k _ =>
    by simpa [mul_sub,sq] using (even_iff_two_dvd.mp (z k).even_mul_pred_self)
  rw [Finset.sum_sub_distrib] at hd
  have hs := even_iff_two_dvd.mp he
  omega

private theorem minH (z : Fin 24 → ℤ) (hz : z ≠ 0) : (32 : ℤ) ≤ ∑ k, (H.mulVec z k)^2 := by
  let w := H.mulVec z
  let t := z 23
  have wd : w ≠ 0 := fun e => hz (H.mulVec_injective_of_det_ne_zero (by rw [detH]; decide) (e.trans H.mulVec_zero.symm))
  have coeff (k j : Fin 24) : H k j = (if j=23 then 1 else 2)*J k j := by
    fin_cases k <;> fin_cases j <;> decide
  have oddcoeff (k j : Fin 24) : H k j % 2 = (if j=23 then 1 else 0) := by
    fin_cases k <;> fin_cases j <;> decide
  have wmod (k : Fin 24) : w k ≡ t [ZMOD 2] := by
    have h : ∑ j, H k j * z j ≡ ∑ j : Fin 24, (if j=23 then 1 else 0)*z j [ZMOD 2] := by
      apply Int.ModEq.sum
      intro j _
      apply Int.ModEq.mul_right
      simp only [Int.ModEq,oddcoeff]
      split <;> decide
    simpa [w,t,Matrix.mulVec,dotProduct,ite_mul] using h
  by_cases e : t % 2 = 0
  · let x (j : Fin 24) := if j=23 then t/2 else z j
    let v := J.mulVec x
    have agree (k : Fin 24) : w k = 2 * v k := by
      change (∑ j, H k j * z j) = 2 * ∑ j, J k j*x j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff]
      by_cases h : j=23
      · subst j
        simp only [x,eq_self,ite_true,one_mul]
        change J k 23 * t = _
        conv_lhs => rw [show t=2*(t/2) by omega]
        ring
      · simp [x,h,mul_assoc]
    have wnorm : (∑ k, (w k)^2) = 4 * ∑ k, (v k)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [agree]; ring
    obtain ⟨a,b,c,r⟩ := repr x
    change 32 ≤ ∑ k, (w k)^2
    rw [wnorm]
    rcases weight a b c with ⟨rfl,rfl,rfl⟩ | hwt
    · have zero : ∀ k : Fin 24, par 0 0 0 k = 0 := by decide
      let y (k) := v k / 2
      have vy (k) : v k = 2*y k := by
        have h : v k % 2 = 0 := (r k).trans (zero k)
        dsimp [y]; omega
      have ny : y ≠ 0 := by
        intro hy
        apply wd
        funext k
        rw [agree,vy,show y k=0 from congrFun hy k]
        norm_num
      have sums : ∀ j : Fin 24, 4 ∣ ∑ k, J k j := by decide
      have sv : 4 ∣ ∑ k, v k := by
        change 4 ∣ ∑ k, ∑ j, J k j * x j
        rw [Finset.sum_comm]
        apply Finset.dvd_sum
        intro j _
        rw [← Finset.sum_mul]
        exact dvd_mul_of_dvd_left (sums j) _
      have sy : Even (∑ k, y k) := by
        simp_rw [vy] at sv
        rw [← Finset.mul_sum] at sv
        apply even_iff_two_dvd.mpr
        omega
      have bound := checker 24 y ny sy
      have vs : ∑ k, (v k)^2 = 4*∑ k, (y k)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [vy]; ring
      omega
    · have low : wt a b c ≤ ∑ k, (v k)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← r]
        change v k % 2 ≤ (v k)^2
        by_cases h : v k=0
        · simp [h]
        · have := sq_pos_of_ne_zero h
          omega
      omega
  · have low : (24:ℤ) ≤ ∑ k, (w k)^2 := by
      have h (k : Fin 24) : (1:ℤ) ≤ (w k)^2 := by
        change 0+1 ≤ (w k)^2
        apply Int.add_one_le_iff.mpr
        apply sq_pos_of_ne_zero
        intro ek
        have he := wmod k
        exact e (by simpa [Int.ModEq,ek] using he.symm)
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => h k)
    have d : 16 ∣ ∑ k, (w k)^2 := norm_div z
    change 32 ≤ ∑ k, (w k)^2
    omega

private theorem leech : ∃ B : Matrix (Fin 24) (Fin 24) ℝ, B.det = 68719476736 ∧
    ∀ z : Fin 24 → ℤ, z ≠ 0 → (32:ℝ) ≤ ∑ i, (∑ j, B i j*(z j : ℝ))^2 := by
  let B := H.map (Int.castRingHom ℝ)
  refine ⟨B,?_,?_⟩
  · change (H.map (Int.castRingHom ℝ)).det = _
    change ((Int.castRingHom ℝ).mapMatrix H).det = _
    rw [← RingHom.map_det,detH]; norm_num
  · intro z hz
    have rows (i : Fin 24) : (∑ j, B i j*(z j : ℝ)) = ((H.mulVec z i : ℤ) : ℝ) := by
      change (∑ j, (H i j : ℝ)*(z j : ℝ)) = ((∑ j, H i j*z j : ℤ) : ℝ)
      push_cast <;> rfl
    simp_rw [rows]
    exact_mod_cast minH z hz

theorem target_bound : target_pred (385914861/200000000000) := by
  obtain ⟨B,d,h⟩ := leech
  have r2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  refine ⟨B,Real.sqrt 8,by positivity,by rw [d]; norm_num,?_,?_⟩
  · have hp : (3141592653/1000000000:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3141592653/1000000000) hp 12
    rw [d,abs_of_pos (by norm_num),show 24=2*12 by decide,pow_mul,r2]
    linarith only [q]
  · intro z hz
    rw [r2]
    exact le_trans (by norm_num) (h z hz)
end SharpBounds

#print axioms SharpBounds.target_bound
