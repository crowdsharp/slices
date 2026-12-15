import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0672-w16-dedekind-psi2-asymp`) feeding `summit-w16-dedekind-psi2-asymp` (Generalized Dedekind ψ_2(n) Asymptotic Horizon Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 7, Offset m = 20) -/
def w9_s0_0672_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((7 : ℝ) * w i + (20 : ℝ))) * (∑ i : Fin n, ((7 : ℝ) * w i + (20 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0672_spec := by
  intro n w lam hw
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i _
    have := hw i
    positivity
  · intro i _
    have := hw i
    positivity
  · intro i _
    have hp : 0 < (7 : ℝ) * w i + 20 := by have := hw i; positivity
    rw [div_mul_cancel₀ _ hp.ne']
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
