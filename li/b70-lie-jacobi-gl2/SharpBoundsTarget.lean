import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing

namespace SharpBounds

/-- Matrix commutator Jacobi identity on `Matrix (Fin 2) (Fin 2) ℝ` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B D : Matrix (Fin 2) (Fin 2) ℝ,
    let br := fun X Y : Matrix (Fin 2) (Fin 2) ℝ => X * Y - Y * X
    ∀ i j : Fin 2, |(br A (br B D) + br B (br D A) + br D (br A B)) i j| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0 : ℝ) := by
  unfold target_pred
  dsimp only
  intro A B D i j
  have h : A*(B*D-D*B)-(B*D-D*B)*A+(B*(D*A-A*D)-(D*A-A*D)*B)+
      (D*(A*B-B*A)-(A*B-B*A)*D) = 0 := by noncomm_ring
  rw [h]
  simp

end SharpBounds

#print axioms SharpBounds.target_bound
