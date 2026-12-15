import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-069-1-skewed-chi2-triangular-discrimin`) feeding `summit-w12-skewed-chi2-triangular-discrimination-u10` (Skewed Pearson–Neyman χ² vs. Triangular-Discrimination All-n f-Divergence Theorem (Weight u = 10)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (30/37, 7/37)) -/
def w12_new_069_1_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((30 : ℝ) / (37 : ℝ)) * (u i) ^ 2 + ((7 : ℝ) / (37 : ℝ)) * (v i) ^ 2 -
      (((30 : ℝ) / (37 : ℝ)) * u i + ((7 : ℝ) / (37 : ℝ)) * v i) ^ 2)) =
      ((210 : ℝ) / (1369 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_069_1_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
