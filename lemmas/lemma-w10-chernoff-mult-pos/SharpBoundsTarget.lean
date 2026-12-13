import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_chernoff_mult_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_chernoff_mult_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-chernoff-mult-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-chernoff-mult-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Multiplicative Chernoff Base Positivity. -/
noncomputable def lemma_w10_chernoff_mult_pos_spec : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < Real.exp δ / ((1 + δ) ^ (1 + δ))

theorem target_lemma : lemma_w10_chernoff_mult_pos_spec := by
  intro d hd
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
