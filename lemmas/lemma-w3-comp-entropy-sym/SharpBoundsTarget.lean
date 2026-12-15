import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_entropy_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_entropy_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-entropy-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-entropy-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetry of Shannon Binary Entropy H₂(p) = H₂(1 - p). -/
noncomputable def lemma_w3_comp_entropy_sym_spec : Prop :=
  ∀ p : ℝ, -(p * Real.log p + (1 - p) * Real.log (1 - p)) = -((1 - p) * Real.log (1 - p) + (1 - (1 - p)) * Real.log (1 - (1 - p)))

theorem target_lemma : lemma_w3_comp_entropy_sym_spec := by
  intro p
  rw [sub_sub_cancel, add_comm (p * Real.log p)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
