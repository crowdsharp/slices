import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1123-emirp-reversible-primes-infinitude`) feeding `summit-emirp-reversible-primes-infinitude` (Infinitude of Base-10 Emirps (Non-Palindromic Digit-Reversible Primes) Conjecture):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 17, Shift m = 6) -/
def w10_s0b_1123_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (17 : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ))) ^ 2 ≤
      (17 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1123_spec := by
  intro n a
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => a i + (6 : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  nlinarith

#print axioms target_lemma
end CrowdSharp.Lemmas
