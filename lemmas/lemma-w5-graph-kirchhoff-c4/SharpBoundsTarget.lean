import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_kirchhoff_c4_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_kirchhoff_c4_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-kirchhoff-c4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-kirchhoff-c4/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 4-Cycle Kirchhoff Resistance Index Kf(C₄) = 5. -/
noncomputable def lemma_w5_graph_kirchhoff_c4_spec : Prop :=
  (((4 : ℝ) ^ 3 - 4) / 12) = 5

theorem target_lemma : lemma_w5_graph_kirchhoff_c4_spec := by
  unfold lemma_w5_graph_kirchhoff_c4_spec
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
