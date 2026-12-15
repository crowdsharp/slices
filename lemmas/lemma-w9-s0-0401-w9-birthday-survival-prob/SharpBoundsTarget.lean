import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0401-w9-birthday-survival-prob`) feeding `summit-w9-birthday-survival-prob` (Birthday Paradox Exact Survival Probability ∏(1 - i/365) Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 32/12) -/
def w9_s0_0401_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((32 : ℝ) * (p i - q i)) ^ 2 / ((12 : ℝ) * q i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0401_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  have hi := hq i
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
