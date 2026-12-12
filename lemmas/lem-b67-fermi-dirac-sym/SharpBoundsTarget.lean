import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b67_fermi_dirac_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b67_fermi_dirac_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b67-fermi-dirac-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b67-fermi-dirac-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Fermi–Dirac Particle-Hole Algebraic Identity: 1/(e^x+1) + 1/(e^{-x}+1) = 1 -/
noncomputable def lem_b67_fermi_dirac_sym_spec : Prop :=
  ∀ x : ℝ, 1 / (Real.exp x + 1) + 1 / (Real.exp (-x) + 1) = 1

theorem target_lemma : lem_b67_fermi_dirac_sym_spec := by
  intro x
  rw [Real.exp_neg]
  have hp := Real.exp_pos x
  have h1 : 0 < Real.exp x+1 := by positivity
  have h2 : 0 < (Real.exp x)⁻¹+1 := by positivity
  field_simp [hp.ne', h1.ne', h2.ne']
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
