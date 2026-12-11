import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0079-erdos-moser-equation`) feeding `summit-erdos-moser-equation` (Erdős–Moser Equation (1^k + 2^k + … + (m−1)^k = m^k)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 6, Offset m = 4) -/
def w9_s0_0079_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((6 : ℝ) * w i + (4 : ℝ))) * (∑ i : Fin n, ((6 : ℝ) * w i + (4 : ℝ)))

theorem target_lemma : w9_s0_0079_spec := by
  intro n w lam hw
  have hp (i : Fin n) : 0 < (6:ℝ)* w i + 4 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hp i).le
  · exact fun i _ => (hp i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hp i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
