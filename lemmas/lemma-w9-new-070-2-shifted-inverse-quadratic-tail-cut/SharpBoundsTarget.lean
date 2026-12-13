import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-070-2-shifted-inverse-quadratic-tail-cut`) feeding `summit-w9-shifted-inverse-quadratic-tail-cutoff-10` (All-Horizon Shifted Inverse-Quadratic Telescoping Tail Bound Above Cutoff N = 10):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 30, Offset m = 4) -/
def w9_new_070_2_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((30 : ℝ) * w i + (4 : ℝ))) * (∑ i : Fin n, ((30 : ℝ) * w i + (4 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_new_070_2_spec := by
  intro n w lam hw
  have hpos (i : Fin n) : 0 < (30 : ℝ) * w i + 4 := by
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
