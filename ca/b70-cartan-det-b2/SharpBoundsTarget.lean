import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Determinant of the `B₂` Cartan matrix (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, -1], ![-2, 2]]
  (∑ j ∈ Finset.range 31, (1 : ℕ)) = 31 ∧
  (C ≤ A.det)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2 : ℝ) := by
  unfold target_pred
  dsimp only
  constructor
  · simp
  · change (2 : ℝ) ≤ (!![2,-1;-2,2] : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [Matrix.det_fin_two]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
