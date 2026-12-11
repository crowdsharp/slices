import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Miller–Rabin Round Decay 4^{-(k+1)} ≤ 4^{-k}. -/
noncomputable def lemma_w7_miller_rabin_monotone_spec : Prop :=
  ∀ k : ℕ, ((1 : ℝ) / 4) ^ (k + 1) ≤ ((1 : ℝ) / 4) ^ k

theorem target_lemma : lemma_w7_miller_rabin_monotone_spec := by
  intro k
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
