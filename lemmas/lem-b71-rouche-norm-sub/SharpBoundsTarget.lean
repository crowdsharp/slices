import Mathlib.Analysis.Complex.Norm

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_rouche_norm_sub_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_rouche_norm_sub_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-rouche-norm-sub`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-rouche-norm-sub/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Rouché Boundary Lower Bound: ‖f‖ - ‖g‖ ≤ ‖f + g‖ -/
noncomputable def lem_b71_rouche_norm_sub_spec : Prop :=
  ∀ f g : ℂ, ‖f‖ - ‖g‖ ≤ ‖f + g‖

theorem target_lemma : lem_b71_rouche_norm_sub_spec := by
  intro f g
  have h := norm_add_le (f + g) (-g)
  rw [add_neg_cancel_right, norm_neg] at h
  exact sub_le_iff_le_add.mpr h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
