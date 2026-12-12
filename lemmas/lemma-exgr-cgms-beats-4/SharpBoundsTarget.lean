/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_cgms_beats_4 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_cgms_beats_4 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-cgms-beats-4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-cgms-beats-4/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# CGMS Breakthrough Margin: 4 − 2^{-7} = 511/128 < 4
CrowdSharp Structural Lemma `lemma-exgr-cgms-beats-4` (Extremal & Ramsey Graph Theory — `summit-campos-griffiths-ramsey-exponential`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-cgms-beats-4`. -/
def exgr_cgms_beats_4 : Prop :=
  (4 : ℝ) - (1 : ℝ) / 128 = (511 : ℝ) / 128 ∧ (511 : ℝ) / 128 < 4

theorem target_lemma : exgr_cgms_beats_4 := by
  unfold exgr_cgms_beats_4
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
