import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-harm-vmvt-beats-weyl-for-large-k/ -/



/-!
# VMVT Beats Weyl Differencing Beginning at Degree k = 6: 6 · 7 = 42 < 64 = 2^{6}
CrowdSharp Structural Lemma `lemma-harm-vmvt-beats-weyl-for-large-k` (Harmonic Analysis & Kakeya — `summit-weyl-exponential-sums`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-vmvt-beats-weyl-for-large-k`. -/
def harm_vmvt_beats_weyl_for_large_k : Prop :=
  (1 : ℝ) / 32 < (1 : ℝ) / (6 * (6 - 1))

theorem target_lemma : harm_vmvt_beats_weyl_for_large_k := by
  unfold harm_vmvt_beats_weyl_for_large_k
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
