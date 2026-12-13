import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_singleton_le_n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_singleton_le_n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-singleton-le-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-singleton-le-n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Singleton Dimension Upper Bound n - d + 1 ≤ n for d ≥ 1. -/
noncomputable def lemma_w6_singleton_le_n_spec : Prop :=
  ∀ n d : ℕ, 1 ≤ d → d ≤ n → n - d + 1 ≤ n

theorem target_lemma : lemma_w6_singleton_le_n_spec := by
  intro n d hd hn
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
