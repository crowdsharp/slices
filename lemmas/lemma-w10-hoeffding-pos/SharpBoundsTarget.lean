import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_hoeffding_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_hoeffding_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-hoeffding-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-hoeffding-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hoeffding Exponential Tail Positivity. -/
noncomputable def lemma_w10_hoeffding_pos_spec : Prop :=
  ∀ n : ℕ, 0 < 2 * Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) ^ 2))

theorem target_lemma : lemma_w10_hoeffding_pos_spec := by
  intro n
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
