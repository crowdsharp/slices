import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Böttcher–Wenzel Commutator Frontier: Dimension n vs. Sharp Constant 2 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ ∀ A B : Matrix (Fin n) (Fin n) ℝ, (∑ i, ∑ j, ((A * B - B * A) i j) ^ 2) ≤ y * (∑ i, ∑ j, (A i j) ^ 2) * (∑ i, ∑ j, (B i j) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private noncomputable def energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

private theorem energy_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    energy (A*B) ≤ energy A * energy B := by
  unfold energy
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k, (A i k)^2) * (∑ k, (B k j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun (j k : Fin n) => (B k j)^2)]

private theorem energy_difference {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    energy (A-B) ≤ 2*energy A + 2*energy B := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.sub_apply]
  nlinarith only [sq_nonneg (A i j+B i j)]

private theorem universal {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    energy (A*B-B*A) ≤ 4*energy A*energy B := by
  have h₁ := energy_mul A B
  have h₂ := energy_mul B A
  calc
    _ ≤ 2*energy (A*B) + 2*energy (B*A) := energy_difference _ _
    _ ≤ _ := by nlinarith only [h₁,h₂]

theorem target_point : pareto_pred 100 4 := by
  exact ⟨by norm_num, by norm_num, 100, by norm_num, by norm_num, universal⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
