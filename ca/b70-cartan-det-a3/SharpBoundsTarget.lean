import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Determinant of the `A₃` Cartan matrix (`C = 4`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (C ≤ A.det)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4 : ℝ) := by
  unfold target_pred
  dsimp only
  constructor
  · simp
  · change (4 : ℝ) ≤ (!![2,-1,0;-1,2,-1;0,-1,2] : Matrix (Fin 3) (Fin 3) ℝ).det
    rw [Matrix.det_fin_three]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
