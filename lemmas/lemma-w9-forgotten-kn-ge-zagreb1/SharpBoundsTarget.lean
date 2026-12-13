import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_forgotten_kn_ge_zagreb1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_forgotten_kn_ge_zagreb1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-forgotten-kn-ge-zagreb1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-forgotten-kn-ge-zagreb1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Forgotten Dominates First Zagreb on Complete Graphs F(K_n) ≥ M₁(K_n). -/
noncomputable def lemma_w9_forgotten_kn_ge_zagreb1_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → n * (n - 1) ^ 2 ≤ n * (n - 1) ^ 3

theorem target_lemma : lemma_w9_forgotten_kn_ge_zagreb1_spec := by
  intro n hn
  exact Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (by decide))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
