import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_graph_torus_diam_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_graph_torus_diam_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-graph-torus-diam-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-graph-torus-diam-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetry of Discrete Torus Diameter diam(C_m □ C_n) = diam(C_n □ C_m). -/
noncomputable def lemma_w5_graph_torus_diam_sym_spec : Prop :=
  ∀ m n : ℕ, m / 2 + n / 2 = n / 2 + m / 2

theorem target_lemma : lemma_w5_graph_torus_diam_sym_spec := by
  intro m n
  exact Nat.add_comm _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
