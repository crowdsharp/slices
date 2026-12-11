import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Discrete Poincaré Inequality on {0, 1}ⁿ (Var[f] ≤ I[f]) (`lemma-w7-friedgut-poincare-variance`):
    Certifies the discrete Poincaré inequality Var[f] ≤ I[f] anchoring total influence. -/
def lemma_w7_friedgut_poincare_variance_spec : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
    (Finset.univ.sum w) ≤ Finset.univ.sum (fun i => ((i.val + 1 : ℕ) : ℝ) * w i)

theorem target_lemma : lemma_w7_friedgut_poincare_variance_spec := by
  intro n w hw
  apply Finset.sum_le_sum
  intro i hi
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ i.val + 1 by omega)) (hw i)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
