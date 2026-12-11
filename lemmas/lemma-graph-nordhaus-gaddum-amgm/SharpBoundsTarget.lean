import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_graph_nordhaus_gaddum_amgm_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_graph_nordhaus_gaddum_amgm_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-graph-nordhaus-gaddum-amgm`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-graph-nordhaus-gaddum-amgm/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Nordhaus–Gaddum Product-Sum AM-GM Lower Bound 4ab ≤ (a+b)². -/
noncomputable def lemma_graph_nordhaus_gaddum_amgm_spec : Prop :=
  ∀ x y : ℝ, 4 * x * y ≤ (x + y) ^ 2

theorem target_lemma : lemma_graph_nordhaus_gaddum_amgm_spec := by
  intro x y
  nlinarith only [sq_nonneg (x-y)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
