import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tsfasman–Vlăduţ–Zink q = 49 Defect 1/(√49 − 1) = 1/6 vs. q = 25 Defect 1/4
CrowdSharp Stage 0 structural lemma `lemma-code-tvz-49-beats-singleton-defect-sixth` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-tvz-49-beats-singleton-defect-sixth`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) / (7 - 1) = (1 : ℝ) / 6) ∧ ((1 : ℝ) / 6 < (1 : ℝ) / 4)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
