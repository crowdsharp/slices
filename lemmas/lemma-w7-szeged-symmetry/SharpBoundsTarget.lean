import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_szeged_symmetry_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_szeged_symmetry_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-szeged-symmetry`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-szeged-symmetry/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite Szeged Symmetry Sz(K_{m,n}) = Sz(K_{n,m}). -/
noncomputable def lemma_w7_szeged_symmetry_spec : Prop :=
  ∀ m n : ℕ, m ^ 2 * n ^ 2 = n ^ 2 * m ^ 2

theorem target_lemma : lemma_w7_szeged_symmetry_spec := by
  intro m n
  exact Nat.mul_comm _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
