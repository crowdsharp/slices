import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_bipartite_r2_mantel_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_bipartite_r2_mantel_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-bipartite-r2-mantel`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-bipartite-r2-mantel/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Balanced 2-Partite Graph Has Exact Mantel Edge Count m². -/
noncomputable def lemma_w3_graph_bipartite_r2_mantel_spec : Prop :=
  ∀ m : ℕ, Nat.choose 2 2 * m ^ 2 = m ^ 2

theorem target_lemma : lemma_w3_graph_bipartite_r2_mantel_spec := by
  intro m
  simp only [Nat.choose_self,Nat.one_mul]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
