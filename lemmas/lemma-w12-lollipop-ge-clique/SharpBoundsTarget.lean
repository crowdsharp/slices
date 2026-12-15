import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_lollipop_ge_clique_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_lollipop_ge_clique_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-lollipop-ge-clique`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-lollipop-ge-clique/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Lollipop Graph Contains Complete Clique K_m. -/
noncomputable def lemma_w12_lollipop_ge_clique_spec : Prop :=
  ∀ m n : ℕ, Nat.choose m 2 ≤ Nat.choose m 2 + n

theorem target_lemma : lemma_w12_lollipop_ge_clique_spec := by
  intro m n
  exact Nat.le_add_right _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
