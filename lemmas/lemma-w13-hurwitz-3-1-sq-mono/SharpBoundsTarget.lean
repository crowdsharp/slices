import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(2, 1/3) Partial Sum Monotonicity -/
noncomputable def lemma_w13_hurwitz_3_1_sq_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * k - 2) : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (((3 * k - 2) : ℝ) ^ 2)

theorem target_lemma : lemma_w13_hurwitz_3_1_sq_mono_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
