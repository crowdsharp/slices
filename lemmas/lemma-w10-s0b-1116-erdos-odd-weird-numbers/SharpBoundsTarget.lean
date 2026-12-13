import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1116-erdos-odd-weird-numbers`) feeding `summit-erdos-odd-weird-numbers` (Erdős Problem #470: Nonexistence of Odd Weird Numbers ($10 Prize)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 10, Shift m = 6) -/
def w10_s0b_1116_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (10 : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ))) ^ 2 ≤
      (10 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1116_spec := by
  intro n a
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => a i + (6 : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  nlinarith

#print axioms target_lemma
end CrowdSharp.Lemmas
