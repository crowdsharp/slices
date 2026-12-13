import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_fact_ge_2pow_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_fact_ge_2pow_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-fact-ge-2pow`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-fact-ge-2pow/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Exponential Factorial Lower Bound 2^{n-1} ≤ n! for n ≥ 1. -/
noncomputable def lemma_w2_comp_fact_ge_2pow_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ Nat.factorial n

theorem target_lemma : lemma_w2_comp_fact_ge_2pow_spec := by
  intro n hn
  have heq : 1 + (n - 1) = n := by omega
  simpa only [Nat.factorial_one, Nat.one_mul, heq] using
    (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n - 1))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
