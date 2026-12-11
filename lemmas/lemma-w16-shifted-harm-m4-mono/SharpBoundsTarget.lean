import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Shifted H (m=4) Monotonicity -/
noncomputable def lemma_w16_shifted_harm_m4_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 4) : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (((k + 4) : ℝ))

theorem target_lemma : lemma_w16_shifted_harm_m4_mono_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
