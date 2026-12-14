import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-18-siegel-zeros`) feeding `summit-siegel-zeros` (Dirichlet GRH & Non-Existence of Landau–Siegel Zeros):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 13, Offset m = 10) -/
def w9_crown_18_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((13 : ℝ) * w i + (10 : ℝ))) * (∑ i : Fin n, ((13 : ℝ) * w i + (10 : ℝ)))

theorem target_lemma : w9_crown_18_spec := by
  intro n w lam hw
  have hweight (i : Fin n) : 0 < (13 : ℝ) * w i + 10 := by
    linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i _
    exact div_nonneg (sq_nonneg _) (hweight i).le
  · intro i _
    exact (hweight i).le
  · intro i _
    rw [div_mul_cancel₀ _ (hweight i).ne']

#print axioms target_lemma

end CrowdSharp.Lemmas
