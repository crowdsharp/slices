import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_wiener_path_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_wiener_path_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-wiener-path-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-wiener-path-step/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Path Wiener Index Increment W(P_{n+1}) - W(P_n) = C(n+1, 2). -/
noncomputable def lemma_w4_graph_wiener_path_step_spec : Prop :=
  ∀ n : ℕ, Nat.choose (n + 2) 3 = Nat.choose (n + 1) 3 + Nat.choose (n + 1) 2

theorem target_lemma : lemma_w4_graph_wiener_path_step_spec := by
  intro n
  rw [Nat.choose_succ_succ' (n+1) 2, Nat.add_comm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
