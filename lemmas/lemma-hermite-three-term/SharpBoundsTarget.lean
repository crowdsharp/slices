import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_hermite_three_term_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_hermite_three_term_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-hermite-three-term`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-hermite-three-term/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Probabilists' Hermite 3-Term Recurrence: He_4(x) = x He_3(x) - 3 He_2(x) -/
noncomputable def lemma_hermite_three_term_spec : Prop :=
  ∀ x : ℝ, x ^ 4 - 6 * x ^ 2 + 3 = x * (x ^ 3 - 3 * x) - 3 * (x ^ 2 - 1)

theorem target_lemma : lemma_hermite_three_term_spec := by
  intro x
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
