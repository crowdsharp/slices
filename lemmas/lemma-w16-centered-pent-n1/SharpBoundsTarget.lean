import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Centered Pentagonal Numbers C₅(n) n=1 -/
noncomputable def lemma_w16_centered_pent_n1_spec : Prop :=
  (5 * (1 : ℝ) * ((1 : ℝ) - 1) / 2 + 1) = 1

theorem target_lemma : lemma_w16_centered_pent_n1_spec := by
  norm_num [lemma_w16_centered_pent_n1_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
