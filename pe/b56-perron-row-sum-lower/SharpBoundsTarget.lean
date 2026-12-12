import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Perron–Frobenius Row-Sum Lower Bound:
    if `A ≥ 0`, `x > 0`, `A x = λ x`, and every row sum is `≥ r`, then `C · r ≤ λ` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (lam r : ℝ),
    1 ≤ n → (∀ i j, 0 ≤ A i j) → (∀ i, 0 < x i) →
    (∀ i, r ≤ ∑ j : Fin n, A i j) →
    (∀ i, (∑ j : Fin n, A i j * x j) = lam * x i) →
    C * r ≤ lam

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n A x lam r hn hA hx hR hEq
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => -x i) ⟨j,Finset.mem_univ _⟩
  have hmx (j : Fin n) : x i ≤ x j := by linarith only [hi j (Finset.mem_univ _)]
  rw [one_mul]
  apply le_of_mul_le_mul_right _ (hx i)
  calc
    _ ≤ (∑ j, A i j)*x i := mul_le_mul_of_nonneg_right (hR i) (hx i).le
    _ ≤ ∑ j, A i j*x j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hmx j) (hA i j))
    _ = _ := hEq i

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
