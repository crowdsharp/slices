import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0087-constant-weight-designs`) feeding `summit-constant-weight-designs` (Constant-Weight Codes & Steiner Systems A(n, d, w)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 14/4) -/
def w9_s0_0087_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((14 : ℝ) * (p i - q i)) ^ 2 / ((4 : ℝ) * q i))

theorem target_lemma : w9_s0_0087_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hq i).le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
