import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-li-yau-gaussian-heat-cancellation/ -/



/-!
# Li–Yau Euclidean Heat-Kernel Exact Cancellation (|x|²/(4t²) − (|x|²/(4t²) − n/(2t)) = n/(2t))
CrowdSharp Stage 0 structural lemma `lemma-geom-li-yau-gaussian-heat-cancellation` feeding `summit-ricci-flow-minimal-surfaces-3manifold-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-li-yau-gaussian-heat-cancellation`. -/
def lemma_statement : Prop :=
  ∀ n x2 t : ℝ, 0 < t → x2 / (4 * t ^ 2) - (x2 / (4 * t ^ 2) - n / (2 * t)) = n / (2 * t)

theorem target_lemma : lemma_statement := by
  intro n x2 t _
  rw [sub_sub_cancel]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
