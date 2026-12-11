import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-weeks-b7p2-theta-vs-cpp`) -/



namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-weeks-b7p2-theta-vs-cpp`):
    Prime-Power Level θ vs. Unconditional Brun–Titchmarsh Constant C_pp(θ) (0 Weil Axioms, Weeks B7 P2 V2).
    Tracks Alben Weeks's unconditional, zero-Weil-axiom prime-power Brun–Titchmarsh frontier as θ crosses 1/2 up toward 2/3. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (0) (0) := by
  refine ⟨le_rfl, le_rfl, fun n w u h hsum => ?_⟩
  have hle : ∑ i : Fin n, w i * (u i)^2 ≤ ∑ i : Fin n, w i := by
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ w i * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg (h i).2.1 (sub_nonneg.mpr (h i).2.2), (h i).2.2])
        (h i).1
      _ = _ := mul_one _
  simpa only [hsum, sub_self, add_zero] using hle

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
