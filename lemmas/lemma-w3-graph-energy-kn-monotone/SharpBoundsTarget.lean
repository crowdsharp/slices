import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_energy_kn_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_energy_kn_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-energy-kn-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-energy-kn-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complete-Graph Energy E(K_n) = 2(n-1) Strictly Increases in n. -/
noncomputable def lemma_w3_graph_energy_kn_monotone_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * (n - 1) < 2 * n

theorem target_lemma : lemma_w3_graph_energy_kn_monotone_spec := by
  intro n hn
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
