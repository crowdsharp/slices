import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b66_rational_circle_id_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b66_rational_circle_id_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b66-rational-circle-id`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b66-rational-circle-id/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Stereographic Circle Identity: (1-t²)² + (2t)² = (1+t²)² -/
noncomputable def lem_b66_rational_circle_id_spec : Prop :=
  ∀ t : ℝ, (1 - t ^ 2) ^ 2 + (2 * t) ^ 2 = (1 + t ^ 2) ^ 2

theorem target_lemma : lem_b66_rational_circle_id_spec := by
  intro t
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
