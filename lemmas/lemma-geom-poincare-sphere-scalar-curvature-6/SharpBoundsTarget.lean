/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-poincare-sphere-scalar-curvature-6`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-poincare-sphere-scalar-curvature-6/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Unit Round n-Sphere Scalar Curvature Formula R(Sⁿ) = n(n−1) Evaluated at n = 3 Equals 6
CrowdSharp Stage 0 structural lemma `lemma-geom-poincare-sphere-scalar-curvature-6` feeding `summit-perelman-poincare-geometrization`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-poincare-sphere-scalar-curvature-6`. -/
def lemma_statement : Prop :=
  ((3 : ℝ) * (3 - 1) = 6) ∧ (∀ R : ℝ, 0 < R → (2 : ℝ) / 3 * R ^ 2 > 0)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, ?_⟩
  intro R hR
  positivity

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
