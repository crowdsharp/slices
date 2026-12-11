import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- β_2(2) = 1 - 3^-2 -/
noncomputable def lemma_w16_beta2_alt_n2_spec : Prop :=
  ∑ k ∈ Finset.range 2, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2) = 1 - (1 : ℝ) / ((3 : ℝ) ^ 2)

theorem target_lemma : lemma_w16_beta2_alt_n2_spec := by
  unfold lemma_w16_beta2_alt_n2_spec
  have hi : Finset.range 2 = {0,1} := by decide
  rw [hi]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
