import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-clifford-torus-area-2pi2-radii/ -/



/-!
# Clifford Torus Equal-Radii Balance in S³ ((1/√2)² + (1/√2)² = 1 & Product 1/2)
CrowdSharp Stage 0 structural lemma `lemma-geom-clifford-torus-area-2pi2-radii` feeding `summit-ricci-flow-minimal-surfaces-3manifold-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-clifford-torus-area-2pi2-radii`. -/
def lemma_statement : Prop :=
  ∀ r₁ r₂ : ℝ, r₁ ^ 2 + r₂ ^ 2 = 1 → r₁ * r₂ ≤ (1 : ℝ) / 2

theorem target_lemma : lemma_statement := by
  intro a b h
  nlinarith only [h, sq_nonneg (a - b)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
