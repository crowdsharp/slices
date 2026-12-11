import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bqp-qldpc-linear-beats-sqrt/ -/



/-!
# Good qLDPC Linear Distance Θ(n) Dominates Surface-Code √n Scaling
CrowdSharp Structural Lemma `lemma-bqp-qldpc-linear-beats-sqrt` (BQP & Quantum Complexity — `summit-qma-qpcp-qip-fault-tolerance`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-qldpc-linear-beats-sqrt`. -/
def bqp_qldpc_linear_beats_sqrt : Prop :=
  ∀ n : ℝ, 1 ≤ n → Real.sqrt n ≤ n

theorem target_lemma : bqp_qldpc_linear_beats_sqrt := by
  intro n hn
  exact Real.sqrt_le_self_iff.mpr (Or.inr hn)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
