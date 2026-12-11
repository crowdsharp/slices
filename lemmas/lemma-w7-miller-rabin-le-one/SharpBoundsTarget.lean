import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Miller–Rabin Error Bound Sub-Unit 4^{-k} ≤ 1. -/
noncomputable def lemma_w7_miller_rabin_le_one_spec : Prop :=
  ∀ k : ℕ, ((1 : ℝ) / 4) ^ k ≤ 1

theorem target_lemma : lemma_w7_miller_rabin_le_one_spec := by
  intro k
  exact pow_le_one₀ (by norm_num) (by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
