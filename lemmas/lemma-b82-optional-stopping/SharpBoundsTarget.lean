import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b82_optional_stopping_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b82_optional_stopping_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b82-optional-stopping`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b82-optional-stopping/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Doob Optional Stopping Theorem for Bounded Stopping Times: Solves gambler's ruin hitting probabilities and expected exit times. -/
noncomputable def lemma_b82_optional_stopping_spec : Prop :=
  ∀ (a N : ℝ), 0 ≤ a → a ≤ N → 0 < N → (a / N) * N + (1 - a / N) * 0 = a

theorem target_lemma : lemma_b82_optional_stopping_spec := by
  intro a N _ _ hN
  rw [mul_zero, add_zero, div_mul_cancel₀ _ hN.ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
