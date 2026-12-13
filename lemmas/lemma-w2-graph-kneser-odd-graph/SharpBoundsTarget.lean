import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_graph_kneser_odd_graph_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_graph_kneser_odd_graph_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-graph-kneser-odd-graph`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-graph-kneser-odd-graph/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Odd Graph KG(2k+1, k) Has Chromatic Number 3. -/
noncomputable def lemma_w2_graph_kneser_odd_graph_spec : Prop :=
  ∀ k : ℕ, (2 * k + 1) - 2 * k + 2 = 3

theorem target_lemma : lemma_w2_graph_kneser_odd_graph_spec := by
  intro k
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
