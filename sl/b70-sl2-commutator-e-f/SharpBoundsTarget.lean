import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Chevalley relation `[E, F] = H` in `sl₂(ℝ)` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let H : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, -1]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
  ∀ i j : Fin 2, |(E * F - F * E - H) i j| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0 : ℝ) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;1,0]
  have h : E * F - F * E = H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H,E,F,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_two]
  unfold target_pred
  dsimp only
  intro i j
  change |(E * F - F * E - H) i j| ≤ (0 : ℝ)
  rw [h,sub_self]
  simp

end SharpBounds

#print axioms SharpBounds.target_bound
