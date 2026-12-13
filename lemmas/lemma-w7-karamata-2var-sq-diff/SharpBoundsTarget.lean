import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Exact Quadratic Majorization Gap x₁² + x₂² − (y₁² + y₂²) = 2 (x₁ − y₁)(y₁ − x₂) (`lemma-w7-karamata-2var-sq-diff`):
    Certifies the exact factored quadratic surplus of Karamata majorization. -/
def lemma_w7_karamata_2var_sq_diff_spec : Prop :=
  ∀ (x1 x2 y1 y2 : ℝ), x1 + x2 = y1 + y2 →
    x1 ^ 2 + x2 ^ 2 - (y1 ^ 2 + y2 ^ 2) = 2 * (x1 - y1) * (y1 - x2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w7_karamata_2var_sq_diff_spec := by
  intro x1 x2 y1 y2 h
  have hy : y2 = x1 + x2 - y1 := by
    rw [h,add_sub_cancel_left]
  rw [hy]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
