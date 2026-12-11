import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Explicit Rational 3-Cycle Witness for f(z) = z² − 29/16 (−1/4 ↦ −7/4 ↦ 5/4 ↦ −1/4!)
CrowdSharp Stage 0 structural lemma `lemma-erg-poonen-minus-29-16-rational-3cycle-witness` feeding `summit-ergodic-rigidity-kam-chaos-arithmetic-dynamics-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-poonen-minus-29-16-rational-3cycle-witness`. -/
def lemma_statement : Prop :=
  (((-1 : ℝ) / 4) ^ 2 - 29 / 16 = -7 / 4) ∧ (((-7 : ℝ) / 4) ^ 2 - 29 / 16 = 5 / 4) ∧ (((5 : ℝ) / 4) ^ 2 - 29 / 16 = -1 / 4)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
