import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_sdd_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_sdd_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-sdd-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-sdd-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite SDD Positivity for Non-Empty Parts. -/
noncomputable def lemma_w12_sdd_pos_spec : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 2 ≤ m ^ 2 + n ^ 2

theorem target_lemma : lemma_w12_sdd_pos_spec := by
  intro m n hm hn
  have h := Nat.add_le_add (Nat.pow_le_pow_left hm 2) (Nat.pow_le_pow_left hn 2)
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
