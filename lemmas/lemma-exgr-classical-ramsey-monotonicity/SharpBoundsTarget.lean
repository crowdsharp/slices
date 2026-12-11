import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_classical_ramsey_monotonicity : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_classical_ramsey_monotonicity := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-classical-ramsey-monotonicity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-classical-ramsey-monotonicity/ (exclude .lake/) -/



/-!
# Exact Classical Ramsey Chain: 6 < 9 < 14 < 18 < 25 < 43 ≤ 46
CrowdSharp Structural Lemma `lemma-exgr-classical-ramsey-monotonicity` (Extremal & Ramsey Graph Theory — `summit-ramsey-exact-classical`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-classical-ramsey-monotonicity`. -/
def exgr_classical_ramsey_monotonicity : Prop :=
  6 < 9 ∧ 9 < 14 ∧ 14 < 18 ∧ 18 < 25 ∧ 25 < 43 ∧ 43 ≤ 46

theorem target_lemma : exgr_classical_ramsey_monotonicity := by
  unfold exgr_classical_ramsey_monotonicity
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
