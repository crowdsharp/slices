import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_grid_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_grid_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-grid-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-grid-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetry of 2D Grid Edge Formula |E(P_m □ P_n)| = |E(P_n □ P_m)|. -/
noncomputable def lemma_w5_graph_grid_sym_spec : Prop :=
  ∀ m n : ℕ, 2 * m * n - m - n = 2 * n * m - n - m

theorem target_lemma : lemma_w5_graph_grid_sym_spec := by
  intro m n
  have h : 2*m*n = 2*n*m := by ring
  rw [h, Nat.sub_sub, Nat.sub_sub, Nat.add_comm m n]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
