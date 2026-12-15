import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1111-prouhet-tarry-escott-ideal-powers`) feeding `summit-prouhet-tarry-escott-ideal-powers` (Prouhet–Tarry–Escott Ideal Equal-Sums-of-Like-Powers Problem (Order n = 11 & All Orders)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 5, Shift m = 6) -/
def w10_s0b_1111_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (5 : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ))) ^ 2 ≤
      (5 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (6 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1111_spec := by
  intro n a
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => a i + (6 : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  nlinarith

#print axioms target_lemma
end CrowdSharp.Lemmas
