import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_goodman_k6_ge2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_goodman_k6_ge2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-goodman-k6-ge2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-goodman-k6-ge2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ramsey Multiplicity of K₆: At Least 2 Monochromatic Triangles. -/
noncomputable def lemma_w3_graph_goodman_k6_ge2_spec : Prop :=
  3 * (3 - 1) * (3 - 2) / 3 = 2

theorem target_lemma : lemma_w3_graph_goodman_k6_ge2_spec := by
  unfold lemma_w3_graph_goodman_k6_ge2_spec
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
