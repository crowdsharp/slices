/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-poincare-quarter-pinching-cp2-barrier`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-poincare-quarter-pinching-cp2-barrier/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quarter-Pinching Fubini–Study Barrier (1/4 ≤ K_min / K_max ≤ 1 & Strict > 1/4 Separation)
CrowdSharp Stage 0 structural lemma `lemma-geom-poincare-quarter-pinching-cp2-barrier` feeding `summit-perelman-poincare-geometrization`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-poincare-quarter-pinching-cp2-barrier`. -/
def lemma_statement : Prop :=
  ∀ kmin kmax : ℝ, 0 < kmax → (1 : ℝ) / 4 * kmax < kmin → (1 : ℝ) / 4 < kmin / kmax

theorem target_lemma : lemma_statement := by
  intro kmin kmax hkmax h
  exact (lt_div_iff₀ hkmax).2 h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
