import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Standard Brin–Page α = 0.85 Google Matrix Worst-Case ℓ₁-Contraction Rate (C = 17/20) (`google-matrix-alpha85-l1-contraction`):
    Smallest universal constant C ≥ 17/20 bounding ‖(17/20) P (x − y)‖₁ ≤ C · ‖x − y‖₁ across all column-stochastic P. -/
def GoogleMatrixAlpha85ContractionBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (P : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ),
      (∀ i j : Fin n, 0 ≤ P i j) → (∀ j : Fin n, ∑ i : Fin n, P i j = 1) →
      (∑ i : Fin n, |(17 / 20 : ℝ) * (∑ j : Fin n, P i j * (x j - y j))|) ≤
        C * (∑ j : Fin n, |x j - y j|)

end SharpBounds

namespace SharpBounds
private theorem contract : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ P i j) →
    (∀ j : Fin n, ∑ i : Fin n, P i j = 1) →
    (∑ i : Fin n, |∑ j : Fin n, P i j * z j|) ≤ (∑ j : Fin n, |z j|) := by
  intro n P z pos cols
  calc
    _ ≤ ∑ i,∑ j,|P i j*z j| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j, ∑ i,P i j*|z j| := by simp only [abs_mul,abs_of_nonneg (pos _ _)]; rw [Finset.sum_comm]
    _ = _ := by simp only [← Finset.sum_mul,cols,one_mul]
theorem target_bound : GoogleMatrixAlpha85ContractionBound (17/20) := by
  refine ⟨by norm_num,?_⟩
  intro n _ P x y pos col
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 17/20),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (contract n P (fun j => x j-y j) pos col) (by norm_num)
end SharpBounds

#print axioms SharpBounds.target_bound
