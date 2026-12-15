import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing

namespace CrowdSharp.Lemmas

/-- 2×2 Matrix Commutator Jacobi Identity -/
noncomputable def lem_b70_matrix_jacobi_2x2_spec : Prop :=
  ∀ A B D : Matrix (Fin 2) (Fin 2) ℝ,
    let br := fun X Y : Matrix (Fin 2) (Fin 2) ℝ => X * Y - Y * X
    br A (br B D) + br B (br D A) + br D (br A B) = 0

theorem target_lemma : lem_b70_matrix_jacobi_2x2_spec := by
  intro A B D
  dsimp only
  noncomm_ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
