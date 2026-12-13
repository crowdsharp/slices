import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_fiedler_c4_eq2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_fiedler_c4_eq2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-fiedler-c4-eq2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-fiedler-c4-eq2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 4-Cycle Fiedler Algebraic Connectivity λ₂(L(C₄)) = 2. -/
noncomputable def lemma_w3_graph_fiedler_c4_eq2_spec : Prop :=
  2 * (1 - Real.cos (2 * Real.pi / 4)) = 2

theorem target_lemma : lemma_w3_graph_fiedler_c4_eq2_spec := by
  unfold lemma_w3_graph_fiedler_c4_eq2_spec
  have h : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [h,Real.cos_pi_div_two]
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
