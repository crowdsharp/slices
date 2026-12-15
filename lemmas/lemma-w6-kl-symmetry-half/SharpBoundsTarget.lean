import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_kl_symmetry_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_kl_symmetry_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-kl-symmetry-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-kl-symmetry-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Binary KL Symmetry Around 1/2: D_KL(p ‖ 1/2) = D_KL(1-p ‖ 1/2). -/
noncomputable def lemma_w6_kl_symmetry_half_spec : Prop :=
  ∀ p : ℝ, p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) = (1 - p) * Real.log (2 * (1 - p)) + p * Real.log (2 * p)

theorem target_lemma : lemma_w6_kl_symmetry_half_spec := by
  intro p
  exact add_comm _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
