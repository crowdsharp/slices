import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Convex Combination Identity Showing (x+z)/2 = (3/2)·((x+y+z)/3) − (1/2)·y (`lemma-w7-popoviciu-midpoint-weights`):
    Certifies the barycentric weight identity behind Popoviciu's general convex-function proof. -/
def lemma_w7_popoviciu_midpoint_weights_spec : Prop :=
  ∀ (x y z : ℝ), (x + z) / 2 + y / 2 = (3 / 2) * ((x + y + z) / 3)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w7_popoviciu_midpoint_weights_spec := by
  intro x y z
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
