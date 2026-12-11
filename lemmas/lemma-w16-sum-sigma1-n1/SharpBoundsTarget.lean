import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Σ σ_1(1) = 1 -/
noncomputable def lemma_w16_sum_sigma1_n1_spec : Prop :=
  ∑ k ∈ Finset.Icc 1 1, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 1) = 1

theorem target_lemma : lemma_w16_sum_sigma1_n1_spec := by
  norm_num [lemma_w16_sum_sigma1_n1_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
