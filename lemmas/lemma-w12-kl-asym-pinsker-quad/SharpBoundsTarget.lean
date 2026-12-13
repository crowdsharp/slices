import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Asymmetric Pinsker Quadratic Term Non-Negativity. -/
noncomputable def lemma_w12_kl_asym_pinsker_quad_spec : Prop :=
  ∀ p : ℝ, 0 ≤ 2 * (p - 1 / 4) ^ 2

theorem target_lemma : lemma_w12_kl_asym_pinsker_quad_spec := by
  intro p
  positivity

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
