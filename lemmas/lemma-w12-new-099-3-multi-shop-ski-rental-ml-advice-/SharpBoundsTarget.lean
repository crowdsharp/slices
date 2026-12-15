import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-099-3-multi-shop-ski-rental-ml-advice-`) feeding `summit-w12-multi-shop-ski-rental-ml-advice-consistency-robustness-frontier` (Learning-Augmented Ski-Rental Consistency–Robustness Pareto Constant Frontier):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (40/49, 9/49)) -/
def w12_new_099_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((40 : ℝ) / (49 : ℝ)) * (u i) ^ 2 + ((9 : ℝ) / (49 : ℝ)) * (v i) ^ 2 -
      (((40 : ℝ) / (49 : ℝ)) * u i + ((9 : ℝ) / (49 : ℝ)) * v i) ^ 2)) =
      ((360 : ℝ) / (2401 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_099_3_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
