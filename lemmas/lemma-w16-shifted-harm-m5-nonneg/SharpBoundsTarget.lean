import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Shifted H (m=5) ≥ 0 -/
noncomputable def lemma_w16_shifted_harm_m5_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 5) : ℝ))

theorem target_lemma : lemma_w16_shifted_harm_m5_nonneg_spec := by
  intro n
  exact Finset.sum_nonneg (fun k _ => by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
