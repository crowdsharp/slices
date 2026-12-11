import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Symmetric Gershgorin ℓ₁ Row-Sum Quadratic-Form Cap (|xᵀ A x| ≤ C · max_i ∑_j |A_{ij}|) (`gershgorin-symmetric-quadratic-bound-factor`):
    Exact sharp multiplier C = 1 bounding symmetric Rayleigh quotients by maximum ℓ₁ row sum. -/
def GershgorinSymmetricQuadraticBoundFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (R : ℝ),
    1 ≤ n → 0 ≤ R →
    (∀ i j : Fin n, A i j = A j i) →
    (∑ i : Fin n, (x i) ^ 2 = 1) →
    (∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R) →
    |∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j| ≤ C * R

end SharpBounds

namespace SharpBounds
theorem target_bound : GershgorinSymmetricQuadraticBoundFactorBound (1) := by
  intro n A x R hn hR sym hx row
  let W (i j : Fin n) := ((x i)^2/2)*|A i j|
  have t (i j) : |x i*A i j*x j| ≤ W i j+W j i := by
    dsimp [W]
    rw [← sym i j,abs_mul,abs_mul]
    have h := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|x i|-|x j|))
    nlinarith only [h, mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|x i|-|x j|)),
      (show |A i j| * |x i|^2 = |A i j| * (x i)^2 by rw [sq_abs]),
      (show |A i j| * |x j|^2 = |A i j| * (x j)^2 by rw [sq_abs])]
  have hrow (i : Fin n) : ∑ j,W i j ≤ R * ((x i)^2/2) := by
    dsimp [W]
    rw [←Finset.mul_sum,mul_comm R]
    exact mul_le_mul_of_nonneg_left (row i) (div_nonneg (sq_nonneg _) (by norm_num))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
  simp only [← Finset.mul_sum,div_eq_mul_inv,←Finset.sum_mul,hx] at hsum
  have h1 := Finset.abs_sum_le_sum_abs (fun i => ∑ j,x i*A i j*x j) Finset.univ
  have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.abs_sum_le_sum_abs (fun j => x i*A i j*x j) Finset.univ)
  have h3 := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => t i j))
  simp only [Finset.sum_add_distrib] at h3
  have hc : (∑ i,∑ j,W j i) = ∑ i,∑ j,W i j := Finset.sum_comm
  rw [hc] at h3
  linarith only [h1,h2,h3,hsum]
end SharpBounds

#print axioms SharpBounds.target_bound
