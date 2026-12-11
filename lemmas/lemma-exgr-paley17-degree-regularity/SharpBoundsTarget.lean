import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_paley17_degree_regularity : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_paley17_degree_regularity := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-paley17-degree-regularity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-paley17-degree-regularity/ (exclude .lake/) -/



/-!
# Paley-17 Witness Arithmetic: 17 = 4·4 + 1 and (17 − 1)/2 = 8 (Self-Complementary 8-Regular)
CrowdSharp Structural Lemma `lemma-exgr-paley17-degree-regularity` (Extremal & Ramsey Graph Theory — `summit-ramsey-exact-classical`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-paley17-degree-regularity`. -/
def exgr_paley17_degree_regularity : Prop :=
  17 % 4 = 1 ∧ (17 - 1) / 2 = 8

theorem target_lemma : exgr_paley17_degree_regularity := by
  unfold exgr_paley17_degree_regularity
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
