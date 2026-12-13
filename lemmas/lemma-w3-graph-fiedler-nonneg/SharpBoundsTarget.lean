import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Non-Negativity of Cycle Algebraic Connectivity 2(1 - cos θ) ≥ 0. -/
noncomputable def lemma_w3_graph_fiedler_nonneg_spec : Prop :=
  ∀ θ : ℝ, 0 ≤ 2 * (1 - Real.cos θ)

theorem target_lemma : lemma_w3_graph_fiedler_nonneg_spec := by
  intro θ
  linarith only [Real.cos_le_one θ]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
