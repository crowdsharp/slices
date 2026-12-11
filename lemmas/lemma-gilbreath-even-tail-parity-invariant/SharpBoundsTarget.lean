import Mathlib.Data.Int.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_gilbreath_even_tail_parity_invariant/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gilbreath Row Parity Invariant (Absolute Differences of Evens Stay Even, |Even − 1| Is Odd) (`lemma-gilbreath-even-tail-parity-invariant`): Certifies that every entry d_{m,k} (m ≥ 1, k ≥ 1) in Gilbreath's triangle is even while d_{m,0} is odd whenever d_{m−1,0} = 1. -/
def lemma_gilbreath_even_tail_parity_invariant_spec : Prop :=
  (∀ a b : ℕ, a % 2 = 0 → b % 2 = 0 → (Int.natAbs ((a : ℤ) - (b : ℤ))) % 2 = 0) ∧
  (∀ b : ℕ, b % 2 = 0 → (Int.natAbs ((b : ℤ) - 1)) % 2 = 1)

theorem target_lemma : lemma_gilbreath_even_tail_parity_invariant_spec := by
  constructor
  · intro a b ha hb
    have h := Int.natAbs_eq_iff.mp (rfl : Int.natAbs ((a : ℤ) - (b : ℤ)) = _)
    rcases h with h | h <;> omega
  · intro b hb
    have h := Int.natAbs_eq_iff.mp (rfl : Int.natAbs ((b : ℤ) - 1) = _)
    rcases h with h | h <;> omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
