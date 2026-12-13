import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b83_hardy_uncertainty_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b83_hardy_uncertainty_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b83-hardy-uncertainty`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b83-hardy-uncertainty/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- n-Dimensional Hardy Inequality (n ≥ 3): Controls inverse-square Coulomb singularities in PDEs and quantum mechanics. -/
noncomputable def lemma_b83_hardy_uncertainty_spec : Prop :=
  ∀ (n : ℝ), 3 ≤ n → (1 : ℝ) / 4 ≤ ((n - 2) / 2) ^ 2

theorem target_lemma : lemma_b83_hardy_uncertainty_spec := by
  intro n hn
  nlinarith only [hn, sq_nonneg (n - 3)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
