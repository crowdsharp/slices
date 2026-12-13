import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_bipartite_star_tree_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_bipartite_star_tree_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-bipartite-star-tree`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-bipartite-star-tree/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Star Graph Unique Spanning Tree τ(K_{1,n}) = 1. -/
noncomputable def lemma_w6_bipartite_star_tree_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ^ (n - 1) * n ^ (1 - 1) = 1

theorem target_lemma : lemma_w6_bipartite_star_tree_spec := by
  intro n hn
  simp only [one_pow, Nat.sub_self, pow_zero, mul_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
