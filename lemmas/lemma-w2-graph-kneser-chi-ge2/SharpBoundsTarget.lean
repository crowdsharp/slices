import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_graph_kneser_chi_ge2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_graph_kneser_chi_ge2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-graph-kneser-chi-ge2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-graph-kneser-chi-ge2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Non-Empty Kneser Graph Chromatic Lower Bound n - 2k + 2 ≥ 2. -/
noncomputable def lemma_w2_graph_kneser_chi_ge2_spec : Prop :=
  ∀ n k : ℕ, 2 * k ≤ n → 2 ≤ n - 2 * k + 2

theorem target_lemma : lemma_w2_graph_kneser_chi_ge2_spec := by
  intro n k _
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
