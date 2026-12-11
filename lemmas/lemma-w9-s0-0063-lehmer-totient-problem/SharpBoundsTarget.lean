import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0063-lehmer-totient-problem`) feeding `summit-lehmer-totient-problem` (Lehmer's Totient Problem (φ(n) | n − 1 ⇒ n Prime?)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 27, Offset m = 3) -/
def w9_s0_0063_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((27 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((27 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_s0_0063_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (27:ℝ)*w i+3 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (h i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
