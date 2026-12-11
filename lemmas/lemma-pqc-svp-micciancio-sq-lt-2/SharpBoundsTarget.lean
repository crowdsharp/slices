import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pqc-svp-micciancio-sq-lt-2/ -/



/-!
# Micciancio SVP Constant Verification: (1414/1000)² < 2
CrowdSharp Structural Lemma `lemma-pqc-svp-micciancio-sq-lt-2` (`summit-lattice-crypto-lll-babai`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pqc-svp-micciancio-sq-lt-2`. -/
def pqc_svp_micciancio_sq_lt_2 : Prop :=
  ((1414 : ℝ) / 1000) ^ 2 < 2 ∧ 2 < ((1415 : ℝ) / 1000) ^ 2

theorem target_lemma : pqc_svp_micciancio_sq_lt_2 := by
  unfold pqc_svp_micciancio_sq_lt_2
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
