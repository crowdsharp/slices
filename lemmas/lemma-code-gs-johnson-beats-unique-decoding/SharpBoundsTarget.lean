import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Guruswami–Sudan Johnson Radius Strictly Beats Unique Decoding (1 − √R > (1 − R)/2 for All √R ∈ (0, 1))
CrowdSharp Stage 0 structural lemma `lemma-code-gs-johnson-beats-unique-decoding` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-gs-johnson-beats-unique-decoding`. -/
def lemma_statement : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → (1 - s ^ 2) / 2 < 1 - s ∧ 1 - s < 1 - s ^ 2

theorem target_lemma : lemma_statement := by
  intro s h₀ h₁
  have h := mul_pos h₀ (sub_pos.mpr h₁)
  constructor
  · nlinarith only [sq_pos_of_pos (sub_pos.mpr h₁)]
  · nlinarith only [h]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
