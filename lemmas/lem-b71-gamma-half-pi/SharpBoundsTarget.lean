/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_gamma_half_pi_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_gamma_half_pi_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-gamma-half-pi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-gamma-half-pi/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Euler Gamma Reflection at 1/2: Γ(1/2) = √π -/
noncomputable def lem_b71_gamma_half_pi_spec : Prop :=
  Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi ∧ ∀ n : ℕ, 0 < Real.Gamma ((n : ℝ) + (1 : ℝ) / 2)

theorem target_lemma : lem_b71_gamma_half_pi_spec := by
  refine ⟨Real.Gamma_one_half_eq, ?_⟩
  intro n
  apply Real.Gamma_pos_of_pos
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
