import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-046-1-lecam-triangular-tv-divergence-rat`) feeding `summit-w9-lecam-triangular-tv-divergence-ratio-7` (Bounded-Likelihood Le Cam Triangular-Discrimination vs. Total-Variation Theorem (Ratio Cap M = 7)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 31/2) -/
def w9_new_046_1_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((31 : ℝ) * (p i - q i)) ^ 2 / ((2 : ℝ) * q i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_new_046_1_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  have h := hq i
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
