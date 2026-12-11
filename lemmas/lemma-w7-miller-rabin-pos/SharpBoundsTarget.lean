import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Miller–Rabin Error Bound Positivity 4^{-k} > 0. -/
noncomputable def lemma_w7_miller_rabin_pos_spec : Prop :=
  ∀ k : ℕ, 0 < ((1 : ℝ) / 4) ^ k

theorem target_lemma : lemma_w7_miller_rabin_pos_spec := by
  intro k
  exact pow_pos (by norm_num) k

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
