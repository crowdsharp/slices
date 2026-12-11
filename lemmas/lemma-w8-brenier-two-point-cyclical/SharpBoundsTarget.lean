import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Two-Point Quadratic Optimality Is Equivalent to Monotonicity (⟨∇φ(x)−∇φ(y), x−y⟩ ≥ 0) (`lemma-w8-brenier-two-point-cyclical`):
    Certifies the algebraic equivalence between quadratic swap optimality and monotone (convex-gradient) maps. -/
def lemma_w8_brenier_two_point_cyclical_spec : Prop :=
  ∀ (x y gx gy : ℝ),
    (x - gx) ^ 2 + (y - gy) ^ 2 ≤ (x - gy) ^ 2 + (y - gx) ^ 2 ↔ 0 ≤ (gx - gy) * (x - y)

theorem target_lemma : lemma_w8_brenier_two_point_cyclical_spec := by
  intro x y gx gy
  constructor <;> intro h <;> nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
