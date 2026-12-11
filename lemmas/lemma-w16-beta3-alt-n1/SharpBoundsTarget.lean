import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- β_3(1) = 1 -/
noncomputable def lemma_w16_beta3_alt_n1_spec : Prop :=
  ∑ k ∈ Finset.range 1, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3) = 1

theorem target_lemma : lemma_w16_beta3_alt_n1_spec := by
  unfold lemma_w16_beta3_alt_n1_spec
  have hi : Finset.range 1 = {0} := by decide
  rw [hi]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
