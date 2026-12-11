import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sidon-distinct-diffs-card/ -/



/-!
# Sidon Set Pairwise-Difference Counting Inequality: |A|(|A| - 1) ≤ 2N
CrowdSharp Structural Lemma `lemma-addc-sidon-distinct-diffs-card` (Additive Combinatorics — `summit-capset-roth-sidon`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sidon-distinct-diffs-card`. -/
def addc_sidon_distinct_diffs_card : Prop :=
  ∀ k N : ℕ, 1 ≤ k → k * (k - 1) ≤ 2 * N → (k - 1) ^ 2 ≤ 2 * N

theorem target_lemma : addc_sidon_distinct_diffs_card := by
  intro k N _ hcount
  rw [pow_two]
  exact (Nat.mul_le_mul_right (k - 1) (Nat.sub_le k 1)).trans hcount

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
