import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_graph_wiener_p3_eq4_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_graph_wiener_p3_eq4_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-graph-wiener-p3-eq4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-graph-wiener-p3-eq4/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 3-Vertex Path and Star Coincide: W(P₃) = W(S₃) = 4. -/
noncomputable def lemma_w4_graph_wiener_p3_eq4_spec : Prop :=
  Nat.choose 4 3 = 4 ∧ (3 - 1) ^ 2 = 4

theorem target_lemma : lemma_w4_graph_wiener_p3_eq4_spec := by
  unfold lemma_w4_graph_wiener_p3_eq4_spec
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
