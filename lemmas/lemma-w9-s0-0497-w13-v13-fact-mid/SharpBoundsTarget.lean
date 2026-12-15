import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0497-w13-v13-fact-mid`) feeding `summit-w13-v13-fact-mid` (13-Adic Valuations v_13(n!) Mid-Scale Envelope Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 17, Offset m = 15) -/
def w9_s0_0497_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((17 : ℝ) * w i + (15 : ℝ))) * (∑ i : Fin n, ((17 : ℝ) * w i + (15 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0497_spec := by
  intro n w lam hw
  have hpos (i : Fin n) : 0 < (17 : ℝ) * w i + 15 := by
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
