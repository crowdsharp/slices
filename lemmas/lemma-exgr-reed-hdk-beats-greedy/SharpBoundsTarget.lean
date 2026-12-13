/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_reed_hdk_beats_greedy : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_reed_hdk_beats_greedy := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-reed-hdk-beats-greedy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-reed-hdk-beats-greedy/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reed Convex Weight Progress: 0 < 1/26 < 1/2 (HDK 2022 Beats Greedy 0 Toward Reed's 1/2)
CrowdSharp Structural Lemma `lemma-exgr-reed-hdk-beats-greedy` (Extremal & Ramsey Graph Theory — `summit-reed-omega-delta-chi-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-reed-hdk-beats-greedy`. -/
def exgr_reed_hdk_beats_greedy : Prop :=
  (0 : ℝ) < (1 : ℝ) / 26 ∧ (1 : ℝ) / 26 < (1 : ℝ) / 2

theorem target_lemma : exgr_reed_hdk_beats_greedy := by
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
