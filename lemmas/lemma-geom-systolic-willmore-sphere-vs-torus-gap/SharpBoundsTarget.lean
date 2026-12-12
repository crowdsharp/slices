import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-systolic-willmore-sphere-vs-torus-gap`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-systolic-willmore-sphere-vs-torus-gap/ (exclude .lake/) -/



/-!
# Willmore Genus Jump: Round Sphere 4π vs. Clifford Torus 2π² (2π² > 4π Since π > 2)
CrowdSharp Stage 0 structural lemma `lemma-geom-systolic-willmore-sphere-vs-torus-gap` feeding `summit-systolic-curvature-geometry`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-systolic-willmore-sphere-vs-torus-gap`. -/
def lemma_statement : Prop :=
  ∀ p : ℝ, 2 < p → 4 * p < 2 * p ^ 2

theorem target_lemma : lemma_statement := by
  intro p hp
  have hp0 : 0 < p := by linarith only [hp]
  nlinarith only [mul_pos hp0 (sub_pos.mpr hp)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
