import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Chebyshev Psi Dominates Theta ψ(N) ≥ ϑ(N). -/
noncomputable def lemma_w7_chebyshev_psi_ge_theta_spec : Prop :=
  ∀ N : ℕ, ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

theorem target_lemma : lemma_w7_chebyshev_psi_ge_theta_spec := by
  intro N
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [if_neg hp]
    exact ArithmeticFunction.vonMangoldt_nonneg

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
