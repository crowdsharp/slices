import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Σ σ_2(k) Monotonicity -/
noncomputable def lemma_w16_sum_sigma2_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 2)

theorem target_lemma : lemma_w16_sum_sigma2_mono_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun d _ => by positivity))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
