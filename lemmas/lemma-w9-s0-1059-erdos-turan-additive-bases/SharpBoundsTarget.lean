import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1059-erdos-turan-additive-bases`) feeding `summit-erdos-turan-additive-bases` (Erdős–Turán Conjecture on Order-2 Additive Bases (Erdős #28)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 24, Offset m = 11) -/
def w9_s0_1059_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((24 : ℝ) * w i + (11 : ℝ))) * (∑ i : Fin n, ((24 : ℝ) * w i + (11 : ℝ)))

theorem target_lemma : w9_s0_1059_spec := by
  intro n w lam hw
  have h (i : Fin n) : 0 < (24:ℝ) * w i + 11 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact div_nonneg (sq_nonneg _) (h i).le
  · exact fun i _ => (h i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (h i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
