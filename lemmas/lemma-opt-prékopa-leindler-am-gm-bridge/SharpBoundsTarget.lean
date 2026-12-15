import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

def lemma_statement : Prop :=
  ∀ sa sb : ℝ, 0 ≤ sa → 0 ≤ sb → sa * sb ≤ (sa ^ 2 + sb ^ 2) / 2

theorem target_lemma : lemma_statement := by
  intro a b _ _
  nlinarith only [sq_nonneg (a - b)]

end SharpBounds

#print axioms SharpBounds.target_lemma
