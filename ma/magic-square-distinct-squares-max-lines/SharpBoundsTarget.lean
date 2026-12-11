import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MagicSquareDistinctSquaresMaxLinesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MagicSquareDistinctSquaresMaxLinesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/magic-square-distinct-squares-max-lines/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Number of Equal-Sum Magic Lines (Out of 8: 3 Rows + 3 Columns + 2 Diagonals) Achieved by 9 Distinct Positive Integer Squares (L_max ≥ C) (`magic-square-distinct-squares-max-lines`):
    Maximum number C of the 8 magic lines (3 rows, 3 columns, 2 diagonals) summing to a common S across 9 distinct positive squares. -/
def MagicSquareDistinctSquaresMaxLinesBound (C : ℝ) : Prop :=
  C ≤ 8 ∧
  ∃ (x : Fin 3 → Fin 3 → ℕ) (S : ℕ),
    (∀ i j : Fin 3, 1 ≤ x i j) ∧
    Function.Injective (fun p : Fin 3 × Fin 3 => x p.1 p.2) ∧
    let lines : List ℕ :=
      [ (x 0 0)^2 + (x 0 1)^2 + (x 0 2)^2,
        (x 1 0)^2 + (x 1 1)^2 + (x 1 2)^2,
        (x 2 0)^2 + (x 2 1)^2 + (x 2 2)^2,
        (x 0 0)^2 + (x 1 0)^2 + (x 2 0)^2,
        (x 0 1)^2 + (x 1 1)^2 + (x 2 1)^2,
        (x 0 2)^2 + (x 1 2)^2 + (x 2 2)^2,
        (x 0 0)^2 + (x 1 1)^2 + (x 2 2)^2,
        (x 0 2)^2 + (x 1 1)^2 + (x 2 0)^2 ]
    C ≤ ((lines.countP (fun v => v == S) : ℕ) : ℝ)

theorem target_bound : MagicSquareDistinctSquaresMaxLinesBound (7) := by
  let x : Fin 3 → Fin 3 → ℕ := ![![127,46,58], ![2,113,94], ![74,82,97]]
  have hpos : ∀ i j : Fin 3, 1 ≤ x i j := by decide +revert
  have hne : ∀ p q : Fin 3 × Fin 3, x p.1 p.2 = x q.1 q.2 → p = q := by decide +revert
  refine ⟨by norm_num, x, 21609, hpos, hne, ?_⟩
  exact_mod_cast (show 7 ≤ _ by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
