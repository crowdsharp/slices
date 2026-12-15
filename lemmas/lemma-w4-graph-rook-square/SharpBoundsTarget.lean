import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_rook_square_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_rook_square_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-rook-square`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-rook-square/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Square Rook Graph K_n □ K_n Has n²(n - 1) Edges. -/
noncomputable def lemma_w4_graph_rook_square_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n * n * (n + n - 2) / 2 = n ^ 2 * (n - 1)

theorem target_lemma : lemma_w4_graph_rook_square_spec := by
  intro n hn
  have hs : n+n-2 = 2*(n-1) := by omega
  rw [hs]
  have hm : n*n*(2*(n-1)) = (n^2*(n-1))*2 := by ring
  rw [hm]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
