import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# 3D Hardy Inequality Optimal Constant ((n − 2)/2)² = 1/4 at n = 3 via Completing the Radial Square
CrowdSharp Stage 0 structural lemma `lemma-geom-hardy-inverse-square-3d-quarter` feeding `summit-sobolev-hardy-log-sobolev`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-hardy-inverse-square-3d-quarter`. -/
def lemma_statement : Prop :=
  (((3 : ℝ) - 2) / 2) ^ 2 = (1 : ℝ) / 4 ∧ ∀ a b : ℝ, 0 ≤ (a + b / 2) ^ 2

theorem target_lemma : lemma_statement := by

  exact ⟨by norm_num, fun a b => sq_nonneg _⟩


end SharpBounds

#print axioms SharpBounds.target_lemma
