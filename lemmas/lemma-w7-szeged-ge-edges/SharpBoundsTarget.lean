import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_szeged_ge_edges_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_szeged_ge_edges_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-szeged-ge-edges`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-szeged-ge-edges/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite Szeged Dominates Edge Count Sz(K_{m,n}) ≥ mn. -/
noncomputable def lemma_w7_szeged_ge_edges_spec : Prop :=
  ∀ m n : ℕ, m * n ≤ m ^ 2 * n ^ 2

theorem target_lemma : lemma_w7_szeged_ge_edges_spec := by
  intro m n
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) m) (Nat.le_self_pow (by decide) n)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
