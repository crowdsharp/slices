import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b68_rearrangement_2d_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b68_rearrangement_2d_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b68-rearrangement-2d`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b68-rearrangement-2d/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 2-Term Rearrangement Identity: (a₁ - a₂)(b₁ - b₂) ≥ 0 → a₁b₁ + a₂b₂ ≥ a₁b₂ + a₂b₁ -/
noncomputable def lem_b68_rearrangement_2d_spec : Prop :=
  ∀ a1 a2 b1 b2 : ℝ, a2 ≤ a1 → b2 ≤ b1 → a1 * b2 + a2 * b1 ≤ a1 * b1 + a2 * b2

theorem target_lemma : lem_b68_rearrangement_2d_spec := by
  intro a₁ a₂ b₁ b₂ ha hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
