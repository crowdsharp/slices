import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_split_ge_clique_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_split_ge_clique_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-split-ge-clique`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-split-ge-clique/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complete Split Graph Contains Clique K_k. -/
noncomputable def lemma_w10_split_ge_clique_spec : Prop :=
  ∀ k m : ℕ, Nat.choose k 2 ≤ Nat.choose k 2 + k * m

theorem target_lemma : lemma_w10_split_ge_clique_spec := by
  intro k m
  exact Nat.le_add_right _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
