import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Faulhaber 7th-Power Sums Monotonicity -/
noncomputable def lemma_w13_faulhaber_k7_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 7 ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ) ^ 7

theorem target_lemma : lemma_w13_faulhaber_k7_mono_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
