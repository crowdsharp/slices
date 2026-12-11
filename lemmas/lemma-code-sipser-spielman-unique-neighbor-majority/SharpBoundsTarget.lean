import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Sipser–Spielman > 3/4 Expansion Implies Strict > 1/2 Unique-Neighbor Majority (2α − 1 > 1/2 when α > 3/4)
CrowdSharp Stage 0 structural lemma `lemma-code-sipser-spielman-unique-neighbor-majority` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-sipser-spielman-unique-neighbor-majority`. -/
def lemma_statement : Prop :=
  ∀ a c s : ℝ, (3 : ℝ) / 4 < a → 0 < c → 0 < s → (1 : ℝ) / 2 * c * s < (2 * a - 1) * c * s

theorem target_lemma : lemma_statement := by
  intro a c s ha hc hs
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hs

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
