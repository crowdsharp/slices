import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b62_poisson_denom_sandwich/ -/



namespace CrowdSharp.Lemmas

/-- Poisson Kernel Denominator Sandwich: (1-r)² ≤ 1 - 2r cos θ + r² ≤ (1+r)² -/
noncomputable def lem_b62_poisson_denom_sandwich_spec : Prop :=
  ∀ r θ : ℝ, 0 ≤ r →
    (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 ∧
    1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r) ^ 2

theorem target_lemma : lem_b62_poisson_denom_sandwich_spec := by
  intro r θ hr
  constructor
  · nlinarith only [mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one θ))]
  · nlinarith only [mul_nonneg hr (show 0 ≤ 1 + Real.cos θ by linarith [Real.neg_one_le_cos θ])]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
