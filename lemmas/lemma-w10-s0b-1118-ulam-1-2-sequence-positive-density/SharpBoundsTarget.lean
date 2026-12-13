import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1118-ulam-1-2-sequence-positive-density`) feeding `summit-ulam-1-2-sequence-positive-density` (Ulam's (1, 2)-Unique-Sum Sequence Positive Natural Density Conjecture):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 12, Shift m = 6) -/
def w10_s0b_1118_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (12 : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ))) ^ 2 ≤
      (12 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1118_spec := by
  intro n a
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => a i + (6 : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  nlinarith

#print axioms target_lemma
end CrowdSharp.Lemmas
