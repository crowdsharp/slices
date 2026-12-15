import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_hadamard_order_4div_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_hadamard_order_4div_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-hadamard-order-4div`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-hadamard-order-4div/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hadmard Sylvester Orders 2^k are Divisible by 4 for k ≥ 2. -/
noncomputable def lemma_w2_comb_hadamard_order_4div_spec : Prop :=
  ∀ k : ℕ, 2 ≤ k → 4 ∣ 2 ^ k

theorem target_lemma : lemma_w2_comb_hadamard_order_4div_spec := by
  intro k hk
  exact Nat.pow_dvd_pow 2 hk

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
