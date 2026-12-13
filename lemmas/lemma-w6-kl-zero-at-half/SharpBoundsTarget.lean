import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_kl_zero_at_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_kl_zero_at_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-kl-zero-at-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-kl-zero-at-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Binary KL Vanishes at Equilibrium D_KL(1/2 ‖ 1/2) = 0. -/
noncomputable def lemma_w6_kl_zero_at_half_spec : Prop :=
  (1 / 2 : ℝ) * Real.log (2 * (1 / 2)) + (1 - 1 / 2) * Real.log (2 * (1 - 1 / 2)) = 0

theorem target_lemma : lemma_w6_kl_zero_at_half_spec := by
  norm_num [lemma_w6_kl_zero_at_half_spec, Real.log_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
