import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-51-erdos-kac-distribution`) feeding `summit-erdos-kac-distribution` (Erdős–Kac Theorem & Normal Order of Prime Factors ω(n)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 22, Offset m = 16) -/
def w9_crown_51_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((22 : ℝ) * w i + (16 : ℝ))) * (∑ i : Fin n, ((22 : ℝ) * w i + (16 : ℝ)))

theorem target_lemma : w9_crown_51_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (22:ℝ) * w i + 16 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (h i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
