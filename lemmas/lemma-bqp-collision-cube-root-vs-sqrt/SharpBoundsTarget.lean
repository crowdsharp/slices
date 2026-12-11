import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bqp-collision-cube-root-vs-sqrt/ -/



/-!
# Quantum Collision N^{1/3} Strictly Beats Grover N^{1/2} for N > 1
CrowdSharp Structural Lemma `lemma-bqp-collision-cube-root-vs-sqrt` (BQP & Quantum Complexity — `summit-w3-quantum-collision-distinctness`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-collision-cube-root-vs-sqrt`. -/
def bqp_collision_cube_root_vs_sqrt : Prop :=
  ∀ N : ℝ, 1 < N → N ^ ((1 : ℝ) / 3) < N ^ ((1 : ℝ) / 2)

theorem target_lemma : bqp_collision_cube_root_vs_sqrt := by
  intro N hN
  exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
