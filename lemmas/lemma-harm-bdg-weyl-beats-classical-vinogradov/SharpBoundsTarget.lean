import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-harm-bdg-weyl-beats-classical-vinogradov/ -/



/-!
# BDG Weyl Exponent Beats Classical Vinogradov at k = 4: 1/(4·(4−1)) = 1/12 vs. Classical 1/(2·4² log 4) — 1/40 < 1/12
CrowdSharp Structural Lemma `lemma-harm-bdg-weyl-beats-classical-vinogradov` (Harmonic Analysis & Kakeya — `summit-weyl-exponential-sums`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-bdg-weyl-beats-classical-vinogradov`. -/
def harm_bdg_weyl_beats_classical_vinogradov : Prop :=
  (1 : ℝ) / (2 * 10) = (1 : ℝ) / 20 ∧ (1 : ℝ) / 20 < (1 : ℝ) / 12

theorem target_lemma : harm_bdg_weyl_beats_classical_vinogradov := by
  unfold harm_bdg_weyl_beats_classical_vinogradov
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
