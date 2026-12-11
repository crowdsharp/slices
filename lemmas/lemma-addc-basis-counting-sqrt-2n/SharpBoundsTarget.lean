/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-basis-counting-sqrt-2n/ -/

import Mathlib.Data.Nat.Basic

/-!
# Thin Order-2 Additive Basis Counting Floor: |A|(|A| + 1)/2 ≥ N + 1
CrowdSharp Structural Lemma `lemma-addc-basis-counting-sqrt-2n` (Additive Combinatorics — `summit-thin-additive-bases`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-basis-counting-sqrt-2n`. -/
def addc_basis_counting_sqrt_2n : Prop :=
  ∀ k N : ℕ, 2 * (N + 1) ≤ k * (k + 1) → 2 * N < (k + 1) ^ 2

theorem target_lemma : addc_basis_counting_sqrt_2n := by
  intro k N h
  have hmul : k * (k + 1) ≤ (k + 1) ^ 2 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
