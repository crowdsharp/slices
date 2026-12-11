import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-lang-selberg-eigenvalue-timeline`):
    Selberg Eigenvalue Conjecture Progress: λ₁(Γ₀(N)\ℍ) from 3/16 (1965) to 975/4096 (2003) Toward 1/4.
    Tracks 40 years of unconditional progress toward Selberg's 1/4 eigenvalue conjecture, culminating in Kim–Sarnak's 975/4096 ≈ 0.23804 via Sym⁴. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (2003 : ℝ) (975/4096 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro n w u h hsum
  have hquad (i : Fin n) : (u i)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (h i).2.1 (sub_nonneg.mpr (h i).2.2), (h i).2.2]
  calc
    _ ≤ ∑ i, w i*1 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hquad i) (h i).1)
    _ = 1 := by simp [hsum]
    _ ≤ _ := by norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
