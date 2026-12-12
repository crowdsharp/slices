/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-katai-orthogonality-bilinear-criterion`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-katai-orthogonality-bilinear-criterion/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Kátai–Bourgain–Sarnak–Ziegler Prime Bilinear Orthogonality Core (|∑ c_n|² ≤ N ∑ |c_n|² Cauchy–Schwarz Step)
CrowdSharp Stage 0 structural lemma `lemma-erg-katai-orthogonality-bilinear-criterion` feeding `summit-sarnak-mobius-disjointness`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-katai-orthogonality-bilinear-criterion`. -/
def lemma_statement : Prop :=
  ∀ c1 c2 : ℝ, (c1 + c2) ^ 2 ≤ 2 * (c1 ^ 2 + c2 ^ 2)

theorem target_lemma : lemma_statement := by
  intro x y
  nlinarith only [sq_nonneg (x-y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
