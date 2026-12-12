import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-clarkson-l4-uniform-convexity-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-clarkson-l4-uniform-convexity-identity/ (exclude .lake/) -/



/-!
# 1D Clarkson L⁴ Inequality ((u + v)⁴ + (u − v)⁴ = 2u⁴ + 12u²v² + 2v⁴ ≤ 8(u⁴ + v⁴) Tight When u = v!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-clarkson-l4-uniform-convexity-identity` feeding `summit-hilbert-banach-foundations`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-clarkson-l4-uniform-convexity-identity`. -/
def lemma_statement : Prop :=
  ∀ u v : ℝ, (u + v) ^ 4 + (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4)

theorem target_lemma : lemma_statement := by
  intro u v
  nlinarith only [sq_nonneg (u ^ 2 - v ^ 2)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
