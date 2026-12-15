import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_johnson_radius_lt_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_johnson_radius_lt_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-johnson-radius-lt-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-johnson-radius-lt-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Elias–Bassalygo Johnson Radius Upper Bound J(δ) < 1/2. -/
noncomputable def lemma_w6_johnson_radius_lt_half_spec : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → (1 - Real.sqrt (1 - 2 * δ)) / 2 < 1 / 2

theorem target_lemma : lemma_w6_johnson_radius_lt_half_spec := by
  intro d _ hd
  have h : 0 < Real.sqrt (1-2*d) := Real.sqrt_pos.2 (by linarith only [hd])
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
