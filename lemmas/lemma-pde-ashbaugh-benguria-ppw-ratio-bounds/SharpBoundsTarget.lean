/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-ashbaugh-benguria-ppw-ratio-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-ashbaugh-benguria-ppw-ratio-bounds/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Payne–Pólya–Weinberger Universal Eigenvalue Ratio Ceiling λ₂(Ω)/λ₁(Ω) ≤ 1 + 4/d (= 3 in 2D, 7/3 in 3D)
CrowdSharp Stage 0 structural lemma `lemma-pde-ashbaugh-benguria-ppw-ratio-bounds` feeding `summit-dirichlet-faber-krahn-weyl`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-ashbaugh-benguria-ppw-ratio-bounds`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) + 4 / 2 = 3) ∧ ((1 : ℝ) + 4 / 3 = (7 : ℝ) / 3) ∧ ((7 : ℝ) / 3 < 3)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
