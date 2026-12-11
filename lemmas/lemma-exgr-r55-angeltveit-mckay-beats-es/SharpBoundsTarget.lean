import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_r55_angeltveit_mckay_beats_es : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_r55_angeltveit_mckay_beats_es := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-r55-angeltveit-mckay-beats-es`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-r55-angeltveit-mckay-beats-es/ (exclude .lake/) -/



/-!
# Angeltveit–McKay R(5, 5) ≤ 46 Beats Erdős–Szekeres C(8, 4) = 70 by 24 Vertices
CrowdSharp Structural Lemma `lemma-exgr-r55-angeltveit-mckay-beats-es` (Extremal & Ramsey Graph Theory — `summit-ramsey-exact-classical`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-r55-angeltveit-mckay-beats-es`. -/
def exgr_r55_angeltveit_mckay_beats_es : Prop :=
  Nat.choose 8 4 = 70 ∧ 46 + 24 = 70

theorem target_lemma : exgr_r55_angeltveit_mckay_beats_es := by
  unfold exgr_r55_angeltveit_mckay_beats_es
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
