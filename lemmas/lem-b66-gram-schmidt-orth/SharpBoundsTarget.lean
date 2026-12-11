import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b66_gram_schmidt_orth_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b66_gram_schmidt_orth_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b66-gram-schmidt-orth`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b66-gram-schmidt-orth/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 2D Gram–Schmidt Exact Orthogonality Lemma -/
noncomputable def lem_b66_gram_schmidt_orth_spec : Prop :=
  ∀ u1 u2 v1 v2 : ℝ, 0 < u1^2 + u2^2 →
    let μ := (u1 * v1 + u2 * v2) / (u1^2 + u2^2)
    u1 * (v1 - μ * u1) + u2 * (v2 - μ * u2) = 0

theorem target_lemma : lem_b66_gram_schmidt_orth_spec := by
  intro u1 u2 v1 v2 h
  dsimp only
  field_simp [ne_of_gt h]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
