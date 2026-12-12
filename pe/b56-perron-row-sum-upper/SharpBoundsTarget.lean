import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Perron–Frobenius Row-Sum Upper Bound:
    if `A ≥ 0`, `x ≥ 0`, `x ≠ 0`, `A x = λ x`, and every row sum is `≤ R`, then `λ ≤ C · R` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (lam R : ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
    (∀ i, (∑ j : Fin n, A i j) ≤ R) →
    (∀ i, (∑ j : Fin n, A i j * x j) = lam * x i) →
    lam ≤ C * R

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n A x lam R hA hx ⟨j,hj⟩ hR hEq
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x ⟨j,Finset.mem_univ _⟩
  have hip : 0 < x i := hj.trans_le (hi _ (Finset.mem_univ _))
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hip
  calc
    _ = ∑ j, A i j*x j := (hEq i).symm
    _ ≤ (∑ j, A i j)*x i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi _ (Finset.mem_univ _)) (hA i j))
    _ ≤ _ := mul_le_mul_of_nonneg_right (hR i) hip.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
