import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-02-binary-goldbach`) feeding `summit-binary-goldbach` (Binary Goldbach & Gapless N = p + P_r):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 12, Offset m = 7) -/
def w9_crown_02_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((12 : ℝ) * w i + (7 : ℝ))) * (∑ i : Fin n, ((12 : ℝ) * w i + (7 : ℝ)))

theorem target_lemma : w9_crown_02_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (12:ℝ) * w i + 7 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · exact fun i _ => div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (h i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
