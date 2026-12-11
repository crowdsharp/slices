import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_graph_cayley_tree_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_graph_cayley_tree_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-graph-cayley-tree-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-graph-cayley-tree-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Positivity of Cayley Spanning Tree Count n^{n-2} ≥ 1. -/
noncomputable def lemma_graph_cayley_tree_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 1 ≤ n ^ (n - 2)

theorem target_lemma : lemma_graph_cayley_tree_pos_spec := by
  intro n hn
  apply one_le_pow₀
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
