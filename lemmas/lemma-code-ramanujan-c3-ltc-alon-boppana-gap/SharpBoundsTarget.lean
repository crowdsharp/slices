import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Ramanujan 2√(d−1) Spectral Ratio Enables Simultaneous Expansion & Local Testability (2√(d−1) < d for All d ≥ 3)
CrowdSharp Stage 0 structural lemma `lemma-code-ramanujan-c3-ltc-alon-boppana-gap` feeding `summit-ramanujan-expanders-cheeger`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-ramanujan-c3-ltc-alon-boppana-gap`. -/
def lemma_statement : Prop :=
  ∀ d : ℝ, 3 ≤ d → 4 * (d - 1) < d ^ 2

theorem target_lemma : lemma_statement := by

  intro d hd
  nlinarith [mul_pos (show 0 < d-2 by linarith) (show 0 < d-2 by linarith)]


end SharpBounds

#print axioms SharpBounds.target_lemma
