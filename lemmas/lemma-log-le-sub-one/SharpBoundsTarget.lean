import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_log_le_sub_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_log_le_sub_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-log-le-sub-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-log-le-sub-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Fundamental Logarithm Tangent Bound: log(u) ≤ u - 1 for all u > 0 -/
noncomputable def lemma_log_le_sub_one_spec : Prop :=
  ∀ u : ℝ, 0 < u → Real.log u ≤ u - 1

theorem target_lemma : lemma_log_le_sub_one_spec := by
  intro u hu
  exact Real.log_le_sub_one_of_pos hu

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
