import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- k-Bonacci Characteristic Value at x = 2 Equals 1. -/
noncomputable def lemma_w7_kbonacci_char_at_2_spec : Prop :=
  ∀ k : ℕ, (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 = 1

theorem target_lemma : lemma_w7_kbonacci_char_at_2_spec := by
  intro k
  rw [pow_succ]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
