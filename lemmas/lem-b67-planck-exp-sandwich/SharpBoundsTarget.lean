import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b67_planck_exp_sandwich_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b67_planck_exp_sandwich_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b67-planck-exp-sandwich`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b67-planck-exp-sandwich/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Planck Blackbody Exponential Sandwich: x ≤ e^x - 1 ≤ e^x (x > 0) -/
noncomputable def lem_b67_planck_exp_sandwich_spec : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ Real.exp x - 1 ∧ Real.exp x - 1 < Real.exp x

theorem target_lemma : lem_b67_planck_exp_sandwich_spec := by
  intro x hx
  have hh := Real.add_one_le_exp x
  exact ⟨by linarith only [hh], by linarith only⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
