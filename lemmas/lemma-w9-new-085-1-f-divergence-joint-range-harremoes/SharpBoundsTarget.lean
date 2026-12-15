import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-085-1-f-divergence-joint-range-harremoes`) feeding `summit-w9-f-divergence-joint-range-harremoes-frontier` (Harremoës–Vajda Joint Range of f-Divergences & Sharp Pinsker-Hierarchy Frontier):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 37/5) -/
def w9_new_085_1_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((37 : ℝ) * (p i - q i)) ^ 2 / ((5 : ℝ) * q i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_new_085_1_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hq i).le)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
