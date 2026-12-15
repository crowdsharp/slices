import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- k-Bonacci Characteristic Value at x = 1 Equals 0. -/
noncomputable def lemma_w7_kbonacci_char_at_1_spec : Prop :=
  ∀ k : ℕ, (1 : ℝ) ^ (k + 1) - 2 * (1 : ℝ) ^ k + 1 = 0

theorem target_lemma : lemma_w7_kbonacci_char_at_1_spec := by
  intro k
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
