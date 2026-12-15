/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-plucker-smooth-plane-curve-genus-formula`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-plucker-smooth-plane-curve-genus-formula/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plücker Smooth Plane Curve Genus Formula g(C_d) = (d−1)(d−2)/2 Certified for Cubic (g=1), Quartic (g=3) & Quintic (g=6)
CrowdSharp Stage 0 structural lemma `lemma-ag-plucker-smooth-plane-curve-genus-formula` feeding `summit-projective-plucker-segre`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-plucker-smooth-plane-curve-genus-formula`. -/
def lemma_statement : Prop :=
  (((3 : ℝ) - 1) * (3 - 2) / 2 = 1) ∧ (((4 : ℝ) - 1) * (4 - 2) / 2 = 3) ∧ (((5 : ℝ) - 1) * (5 - 2) / 2 = 6)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
