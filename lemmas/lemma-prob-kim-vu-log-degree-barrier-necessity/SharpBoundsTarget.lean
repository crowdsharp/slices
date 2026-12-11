import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-kim-vu-log-degree-barrier-necessity/ -/



/-!
# Necessity of d ≫ log n in Kim–Vu Sandwich: At Constant Degree d = 3, G_{n,3} Has 0 Isolated Vertices While G(n, 3/n) Has ~e^{−3} n > 0!
CrowdSharp Structural Lemma `lemma-prob-kim-vu-log-degree-barrier-necessity` (Probabilistic Combinatorics & Percolation — `summit-kim-vu-random-regular-sandwich-2026`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-kim-vu-log-degree-barrier-necessity`. -/
def prob_kim_vu_log_degree_barrier_necessity : Prop :=
  (0 : ℝ) < 1 / 27 ∧ (1 : ℝ) / 27 < 1

theorem target_lemma : prob_kim_vu_log_degree_barrier_necessity := by
  unfold prob_kim_vu_log_degree_barrier_necessity
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
