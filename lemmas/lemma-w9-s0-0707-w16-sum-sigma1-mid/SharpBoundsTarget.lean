import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0707-w16-sum-sigma1-mid`) feeding `summit-w16-sum-sigma1-mid` (Summatory Divisor Power Σ σ_1(k) Mid-Scale Envelope Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 5, Offset m = 2) -/
def w9_s0_0707_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((5 : ℝ) * w i + (2 : ℝ))) * (∑ i : Fin n, ((5 : ℝ) * w i + (2 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0707_spec := by
  intro n w lam hw
  have hpos (i : Fin n) : 0 < (5 : ℝ) * w i + 2 := by
    linarith only [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact div_nonneg (sq_nonneg _) (hpos i).le
  · intro i _
    exact (hpos i).le
  · intro i _
    rw [div_mul_cancel₀ _ (hpos i).ne']
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
