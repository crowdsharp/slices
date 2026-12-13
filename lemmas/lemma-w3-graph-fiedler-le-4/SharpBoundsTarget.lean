import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_fiedler_le_4_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_fiedler_le_4_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-fiedler-le-4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-fiedler-le-4/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Universal Upper Bound on Cycle Laplacian Spectrum: 2(1 - cos θ) ≤ 4. -/
noncomputable def lemma_w3_graph_fiedler_le_4_spec : Prop :=
  ∀ θ : ℝ, 2 * (1 - Real.cos θ) ≤ 4

theorem target_lemma : lemma_w3_graph_fiedler_le_4_spec := by
  intro θ
  linarith only [Real.neg_one_le_cos θ]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
