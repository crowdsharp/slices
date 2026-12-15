import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_kl_pinsker_quad_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_kl_pinsker_quad_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-kl-pinsker-quad`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-kl-pinsker-quad/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Pinsker Quadratic Lower Term Non-Negativity 2(p - 1/2)² ≥ 0. -/
noncomputable def lemma_w6_kl_pinsker_quad_spec : Prop :=
  ∀ p : ℝ, 0 ≤ 2 * (p - 1 / 2) ^ 2

theorem target_lemma : lemma_w6_kl_pinsker_quad_spec := by
  intro p
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
