import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0687-w16-jordan-j7-asymp`) feeding `summit-w16-jordan-j7-asymp` (Jordan Totient J_7(n) Asymptotic Horizon Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 22, Offset m = 20) -/
def w9_s0_0687_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((22 : ℝ) * w i + (20 : ℝ))) * (∑ i : Fin n, ((22 : ℝ) * w i + (20 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0687_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (22 : ℝ) * w i + 20 := by linarith only [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · exact fun i _ => div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i _
    rw [div_mul_cancel₀ _ (h i).ne']
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
