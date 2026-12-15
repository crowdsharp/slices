import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-104-3-atomic-splittable-congestion-pol`) feeding `summit-w12-atomic-splittable-congestion-polynomial-poa-frontier` (Roughgarden–Schoppmann Smoothness Frontier for Atomic & Multiclass Routing Games):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (14/24, 10/24)) -/
def w12_new_104_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((14 : ℝ) / (24 : ℝ)) * (u i) ^ 2 + ((10 : ℝ) / (24 : ℝ)) * (v i) ^ 2 -
      (((14 : ℝ) / (24 : ℝ)) * u i + ((10 : ℝ) / (24 : ℝ)) * v i) ^ 2)) =
      ((140 : ℝ) / (576 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_104_3_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
