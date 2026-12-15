import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-104-2-atomic-splittable-congestion-pol`) feeding `summit-w12-atomic-splittable-congestion-polynomial-poa-frontier` (Roughgarden–Schoppmann Smoothness Frontier for Atomic & Multiclass Routing Games):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (13/23, 10/23)) -/
def w12_new_104_2_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((13 : ℝ) / (23 : ℝ)) * (u i) ^ 2 + ((10 : ℝ) / (23 : ℝ)) * (v i) ^ 2 -
      (((13 : ℝ) / (23 : ℝ)) * u i + ((10 : ℝ) / (23 : ℝ)) * v i) ^ 2)) =
      ((130 : ℝ) / (529 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_104_2_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
