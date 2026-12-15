import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_sin_strip_cosh_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_sin_strip_cosh_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-sin-strip-cosh`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-sin-strip-cosh/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complex Sine Strip Identity: sin²x + sinh²y ≤ cosh²y -/
noncomputable def lem_b71_sin_strip_cosh_spec : Prop :=
  ∀ x y : ℝ, (Real.sin x) ^ 2 + (Real.sinh y) ^ 2 ≤ (Real.cosh y) ^ 2

theorem target_lemma : lem_b71_sin_strip_cosh_spec := by
  intro x y
  have h := Real.sin_sq_add_cos_sq x
  have hy := Real.cosh_sq_sub_sinh_sq y
  nlinarith [sq_nonneg (Real.cos x)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
