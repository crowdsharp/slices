import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-heath-brown-generalized-vaughan/ -/



namespace CrowdSharp.Lemmas

/-- Alternating binomial identity underlying Heath-Brown's decomposition: for M = ∏_{m≤z} μ(m), (1 - M·ζ)^k = 0 on n ≤ z^k. -/
def heath_brown_binomial_cancel_spec : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) * (Nat.choose k j : ℤ)) = 0

theorem target_lemma : heath_brown_binomial_cancel_spec := by
  intro k hk
  exact Int.alternating_sum_range_choose_of_ne (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
