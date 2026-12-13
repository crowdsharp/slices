import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_grid_square_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_grid_square_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-grid-square`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-grid-square/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Square Grid P_n □ P_n Has Exactly 2n(n - 1) Edges. -/
noncomputable def lemma_w5_graph_grid_square_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * n * n - n - n = 2 * n * (n - 1)

theorem target_lemma : lemma_w5_graph_grid_square_spec := by
  intro n hn
  rw [Nat.sub_sub, Nat.mul_sub, Nat.mul_one]
  rw [show n+n = 2*n by omega]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
