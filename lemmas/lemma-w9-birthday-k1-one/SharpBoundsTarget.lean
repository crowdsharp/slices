import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Birthday Survival at k = 1 Equals 1. -/
noncomputable def lemma_w9_birthday_k1_one_spec : Prop :=
  ∏ i ∈ Finset.range 1, (1 - (i : ℝ) / 365) = 1

theorem target_lemma : lemma_w9_birthday_k1_one_spec := by
  norm_num [lemma_w9_birthday_k1_one_spec, Finset.prod_range_succ]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
