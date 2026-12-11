import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0047-squarefree-polynomials`) feeding `summit-squarefree-polynomials` (Squarefree Values of High-Degree Polynomials f(n)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 11, Offset m = 3) -/
def w9_s0_0047_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((11 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((11 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_s0_0047_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (11:ℝ) * w i + 3 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · exact fun i _ => div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (h i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
