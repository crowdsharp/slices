import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_johnson_radius_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_johnson_radius_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-johnson-radius-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-johnson-radius-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Elias–Bassalygo Johnson Radius Positivity. -/
noncomputable def lemma_w6_johnson_radius_pos_spec : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → 0 < (1 - Real.sqrt (1 - 2 * δ)) / 2

theorem target_lemma : lemma_w6_johnson_radius_pos_spec := by
  intro d hd hd'
  have h : Real.sqrt (1-2*d) < 1 :=
    (Real.sqrt_lt' (show (0:ℝ) < 1 by positivity)).2 (by linarith only [hd])
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
