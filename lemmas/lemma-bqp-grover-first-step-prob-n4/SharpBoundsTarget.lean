import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bqp-grover-first-step-prob-n4/ -/



/-!
# Grover Exact 1-Query Certainty at N = 4: sin²(3 · π/6) = 1
CrowdSharp Structural Lemma `lemma-bqp-grover-first-step-prob-n4` (BQP & Quantum Complexity — `summit-w3-grover-quantum-search`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-grover-first-step-prob-n4`. -/
def bqp_grover_first_step_prob_n4 : Prop :=
  Real.sin (3 * (Real.pi / 6)) ^ 2 = 1

theorem target_lemma : bqp_grover_first_step_prob_n4 := by
  unfold bqp_grover_first_step_prob_n4
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
