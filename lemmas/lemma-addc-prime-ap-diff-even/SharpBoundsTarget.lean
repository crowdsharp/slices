import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-prime-ap-diff-even/ -/



/-!
# Every 3-AP of Odd Primes Has Even Common Difference (2 | d)
CrowdSharp Structural Lemma `lemma-addc-prime-ap-diff-even` (Additive Combinatorics — `summit-green-tao-primes-ap`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-prime-ap-diff-even`. -/
def addc_prime_ap_diff_even : Prop :=
  ∀ p₁ p₂ : ℕ, p₁ % 2 = 1 → p₂ % 2 = 1 → p₁ ≤ p₂ → 2 ∣ (p₂ - p₁)

theorem target_lemma : addc_prime_ap_diff_even := by
  intro p₁ p₂ h₁ h₂ hle
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
