import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_gp_cubic_handshake_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_gp_cubic_handshake_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-gp-cubic-handshake`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-gp-cubic-handshake/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Generalized Petersen GP(n, k) Handshaking: 3·(2n) = 2·(3n). -/
noncomputable def lemma_w5_graph_gp_cubic_handshake_spec : Prop :=
  ∀ n : ℕ, 3 * (2 * n) = 2 * (3 * n)

theorem target_lemma : lemma_w5_graph_gp_cubic_handshake_spec := by
  intro n
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
