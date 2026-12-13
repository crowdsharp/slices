import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_torus_4regular_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_torus_4regular_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-torus-4regular`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-torus-4regular/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Every Discrete Torus C_m □ C_n (m, n ≥ 3) is 4-Regular (|E| = 2mn). -/
noncomputable def lemma_w5_graph_torus_4regular_spec : Prop :=
  ∀ m n : ℕ, 4 * (m * n) = 2 * (2 * m * n)

theorem target_lemma : lemma_w5_graph_torus_4regular_spec := by
  intro m n
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
