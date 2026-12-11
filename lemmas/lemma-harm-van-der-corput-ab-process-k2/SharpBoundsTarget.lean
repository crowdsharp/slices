import Mathlib.Tactic.NormNum
/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-harm-van-der-corput-ab-process-k2/ -/

import Mathlib.Data.Real.Basic

/-!
# Weyl–van der Corput Quadratic Saving Exponent: 1 / 2^{2 − 1} = 1/2 and Cubic 1 / 2^{3 − 1} = 1/4
CrowdSharp Structural Lemma `lemma-harm-van-der-corput-ab-process-k2` (Harmonic Analysis & Kakeya — `summit-weyl-exponential-sums`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-van-der-corput-ab-process-k2`. -/
def harm_van_der_corput_ab_process_k2 : Prop :=
  (1 : ℝ) / (2 ^ 1) = 1 / 2 ∧ (1 : ℝ) / (2 ^ 2) = 1 / 4 ∧ (1 : ℝ) / (2 ^ 3) = 1 / 8

theorem target_lemma : harm_van_der_corput_ab_process_k2 := by
  norm_num [harm_van_der_corput_ab_process_k2]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
