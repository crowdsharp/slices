import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_zmod_prime_power_sum_vanishing/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Finite-Field Power-Sum Vanishing Lemma (∑_{x ∈ ZMod p} x^k = 0 for All 0 ≤ k < p − 1) (`lemma-zmod-prime-power-sum-vanishing`): For k = 0, ∑_{x∈ZMod p} 1 = p = 0 in ZMod p; for 1 ≤ k < p − 1, multiplying by a primitive root g ∈ (ZMod p)ˣ satisfies (g^k − 1) ∑ x^k = 0 with g^k ≠ 1! -/
def lemma_zmod_prime_power_sum_vanishing_spec : Prop :=
  ∀ (p k : ℕ) [Fact (Nat.Prime p)],
    k + 1 < p →
    (∑ x : ZMod p, x ^ k) = 0

theorem target_lemma : lemma_zmod_prime_power_sum_vanishing_spec := by
  intro p k hp hk
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
