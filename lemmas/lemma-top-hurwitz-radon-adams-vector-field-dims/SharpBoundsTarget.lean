/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-hurwitz-radon-adams-vector-field-dims`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-hurwitz-radon-adams-vector-field-dims/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hurwitz Division Algebra Dimensions {1, 2, 4, 8} Minus 1 Yield Exact Parallelizable Sphere Dimensions {0, 1, 3, 7}
CrowdSharp Stage 0 structural lemma `lemma-top-hurwitz-radon-adams-vector-field-dims` feeding `summit-bott-adams-exotic-spheres`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-hurwitz-radon-adams-vector-field-dims`. -/
def lemma_statement : Prop :=
  (((1 : ℝ) - 1 = 0) ∧ ((2 : ℝ) - 1 = 1) ∧ ((4 : ℝ) - 1 = 3) ∧ ((8 : ℝ) - 1 = 7)) ∧ ((1 : ℝ) + 2 + 4 + 8 = 15)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
