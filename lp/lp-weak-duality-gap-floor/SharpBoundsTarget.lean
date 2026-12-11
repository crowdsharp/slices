import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Standard-Form Linear Programming Primal–Dual Weak Duality Gap Floor (cᵀ x − bᵀ y ≥ C) (`lp-weak-duality-gap-floor`):
    Exact universal primal-dual gap lower bound C = 0 for symmetric linear programs. -/
def LpWeakDualityGapFloorBound (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b y : Fin m → ℝ) (c x : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x j ∧ (∑ i : Fin m, A i j * y i) ≤ c j) →
    (∀ i : Fin m, 0 ≤ y i ∧ b i ≤ (∑ j : Fin n, A i j * x j)) →
    C ≤ (∑ j : Fin n, c j * x j) - (∑ i : Fin m, b i * y i)

end SharpBounds

namespace SharpBounds
private theorem dualPair {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i, (∑ j, A i j*x j)*y i) = ∑ j, x j*(∑ i, A i j*y i) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem target_bound : LpWeakDualityGapFloorBound (0) := by
  intro m n A b y c x hx hy
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ i, (∑ j, A i j*x j)*y i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy i).2 (hy i).1
    _ = _ := dualPair A x y
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [mul_comm (c j)]
      exact mul_le_mul_of_nonneg_left (hx j).2 (hx j).1
end SharpBounds

#print axioms SharpBounds.target_bound
