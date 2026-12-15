import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_rook_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_rook_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-rook-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-rook-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetry of Rook Graph Edge Formula |E(K_m □ K_n)| = |E(K_n □ K_m)|. -/
noncomputable def lemma_w4_graph_rook_sym_spec : Prop :=
  ∀ m n : ℕ, m * n * (m + n - 2) / 2 = n * m * (n + m - 2) / 2

theorem target_lemma : lemma_w4_graph_rook_sym_spec := by
  intro m n
  rw [Nat.mul_comm m n, Nat.add_comm m n]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
