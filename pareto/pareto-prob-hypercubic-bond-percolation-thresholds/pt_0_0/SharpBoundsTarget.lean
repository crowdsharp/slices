import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-prob-hypercubic-bond-percolation-thresholds`) -/



namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-prob-hypercubic-bond-percolation-thresholds`):
    Hypercubic Lattice ℤ^d Bond Percolation Critical Threshold p_c(ℤ^d) Across Dimension d (1D → 2D → 3D → 4D).
    Charts how extra spatial dimensions lower the bond percolation phase-transition threshold toward Kesten's 1/(2d) high-dimensional asymptotic. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (0) (0) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro n w u h hw
  simp only [sub_zero,add_zero]
  calc
    _ ≤ ∑ i : Fin n, w i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hw₀,hu₀,hu₁⟩ := h i
      have hs : u i ^ 2 ≤ 1 := by nlinarith only [hu₁,mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hw₀
    _ = 1 := hw

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
