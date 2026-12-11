import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.VecNotation

namespace SharpBounds

/-- Arnold's Cat Map leading eigenvalue `(3 + √5)/2 ≥ C` (exact `φ² ≈ 2.618034`). -/
def target_pred (C : ℝ) : Prop :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 1]]
  ∀ lam : ℝ, lam ^ 2 - Matrix.trace A * lam + A.det = 0 → 1 < lam → C ≤ lam

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2618033988/1000000000 : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2,1],![1,1]]
  change ∀ lam : ℝ, lam^2-Matrix.trace A*lam+A.det=0 → 1<lam → _
  have htr : Matrix.trace A=3 := by
    norm_num [Matrix.trace, Matrix.diag,Fin.sum_univ_two,A]
  have hdet : A.det=1 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  intro lam hlam hbig
  rw [htr,hdet] at hlam
  by_contra! h
  have hpos := mul_nonneg (show 0≤lam-1 by linarith)
    (show 0≤(2618033988/1000000000:ℝ)-lam by linarith)
  nlinarith only [hpos,hlam,h]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
