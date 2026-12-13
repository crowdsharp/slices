import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1161-pollock-five-tetrahedral-numbers`) feeding `summit-pollock-five-tetrahedral-numbers` (Pollock's Five-Tetrahedral-Numbers Conjecture (Every n ∈ ℕ Is a Sum of ≤ 5 Tetrahedral Numbers)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 14, Shift m = 7) -/
def w10_s0b_1161_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (14 : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ))) ^ 2 ≤
      (14 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1161_spec := by
  intro n a
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => a i + (7 : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  nlinarith

#print axioms target_lemma
end CrowdSharp.Lemmas
