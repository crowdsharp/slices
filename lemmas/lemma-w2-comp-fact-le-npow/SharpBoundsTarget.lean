import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_fact_le_npow_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_fact_le_npow_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-fact-le-npow`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-fact-le-npow/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Factorial Upper Bound n! ≤ n^n for Sorting Upper-Bound Comparison. -/
noncomputable def lemma_w2_comp_fact_le_npow_spec : Prop :=
  ∀ n : ℕ, Nat.factorial n ≤ n ^ n

theorem target_lemma : lemma_w2_comp_fact_le_npow_spec := by
  exact Nat.factorial_le_pow

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
