import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b63_smooth_step_opt_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b63_smooth_step_opt_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b63-smooth-step-opt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b63-smooth-step-opt/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Optimal Smooth Step Quadratic Identity: η - (L/2)η² = 1/(2L) - (L/2)(η - 1/L)² -/
noncomputable def lem_b63_smooth_step_opt_spec : Prop :=
  ∀ L η : ℝ, 0 < L → η - (L / 2) * η ^ 2 = 1 / (2 * L) - (L / 2) * (η - 1 / L) ^ 2

theorem target_lemma : lem_b63_smooth_step_opt_spec := by
  intro L η hL
  field_simp [ne_of_gt hL]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
