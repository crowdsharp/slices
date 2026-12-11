/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_popoviciu_centroid_convex_weights_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_popoviciu_centroid_convex_weights_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-popoviciu-centroid-convex-weights`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-popoviciu-centroid-convex-weights/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Popoviciu Centroid Barycentric Weights Identity ((x+z)/2 = (3/4)((x+y+z)/3) + (1/4)z + (x − y)/4 ... Exact 3-Point Split!) (`lemma-popoviciu-centroid-convex-weights`): Proves the exact Karamata majorization weights for Popoviciu's 6-tuple: when x ≤ y ≤ g = (x+y+z)/3 ≤ z, the triple (z, g, g) + (y, x, g) majorizes ((y+z)/2, (z+x)/2, (x+y)/2) doubled because z ≥ max((y+z)/2, (z+x)/2) and z + 3g + x + y = 2((x+y)/2 + (y+z)/2 + (z+x)/2)! -/
def lemma_popoviciu_centroid_convex_weights_spec : Prop :=
  ∀ x y z : ℝ,
    let g := (x + y + z) / 3
    x ≤ y → y ≤ g →
    (g ≤ z) ∧ ((y + z) / 2 ≤ z) ∧ (x ≤ (x + y) / 2) ∧
    (x + y + z + 3 * g = 2 * ((x + y) / 2 + (y + z) / 2 + (z + x) / 2))

theorem target_lemma : lemma_popoviciu_centroid_convex_weights_spec := by
  intro x y z g hxy hyg
  dsimp [g] at hyg ⊢
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
