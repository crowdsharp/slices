import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-1016-w9-birthday-survival-prob`) feeding `summit-w9-birthday-survival-prob` (Birthday Paradox Exact Survival Probability ∏(1 - i/365) Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (33/59, 26/59)) -/
def w12_s0d_1016_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((33 : ℝ) / (59 : ℝ)) * (u i) ^ 2 + ((26 : ℝ) / (59 : ℝ)) * (v i) ^ 2 -
      (((33 : ℝ) / (59 : ℝ)) * u i + ((26 : ℝ) / (59 : ℝ)) * v i) ^ 2)) =
      ((858 : ℝ) / (3481 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_1016_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
