import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b62_sinc_abs_le_one/ -/



namespace CrowdSharp.Lemmas

/-- Trigonometric Lipschitz Bound: |sin x| ≤ |x| -/
noncomputable def lem_b62_sinc_abs_le_one_spec : Prop :=
  ∀ x : ℝ, |Real.sin x| ≤ |x|

theorem target_lemma : lem_b62_sinc_abs_le_one_spec := by
  intro x
  exact Real.abs_sin_le_abs

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
