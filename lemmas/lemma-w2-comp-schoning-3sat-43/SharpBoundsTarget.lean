import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_schoning_3sat_43_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_schoning_3sat_43_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-schoning-3sat-43`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-schoning-3sat-43/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Schöning 3-SAT Base Equals 4/3. -/
noncomputable def lemma_w2_comp_schoning_3sat_43_spec : Prop :=
  (2 : ℝ) - 2 / (3 : ℝ) = 4 / 3

theorem target_lemma : lemma_w2_comp_schoning_3sat_43_spec := by
  unfold lemma_w2_comp_schoning_3sat_43_spec
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
