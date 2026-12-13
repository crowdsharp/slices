import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Chebyshev Second Function Non-Negativity ψ(N) ≥ 0. -/
noncomputable def lemma_w7_chebyshev_psi_nonneg_spec : Prop :=
  ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

theorem target_lemma : lemma_w7_chebyshev_psi_nonneg_spec := by
  intro N
  exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
