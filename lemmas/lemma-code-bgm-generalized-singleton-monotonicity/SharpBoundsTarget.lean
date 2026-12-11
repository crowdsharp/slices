import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Shangguan–Tamo–BGM Generalized Singleton List-Radius Monotonicity (L/(L+1) < (L+1)/(L+2) < 1)
CrowdSharp Stage 0 structural lemma `lemma-code-bgm-generalized-singleton-monotonicity` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-bgm-generalized-singleton-monotonicity`. -/
def lemma_statement : Prop :=
  ∀ L : ℝ, 1 ≤ L → L / (L + 1) < (L + 1) / (L + 2) ∧ L / (L + 1) < 1

theorem target_lemma : lemma_statement := by
  intro L hL
  have h₁ : 0 < L + 1 := by linarith
  have h₂ : 0 < L + 2 := by linarith
  constructor
  · apply (div_lt_div_iff₀ h₁ h₂).2
    nlinarith
  · exact (div_lt_one h₁).2 (by linarith)

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
