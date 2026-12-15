import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_apery_z3_ge_z2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_apery_z3_ge_z2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-apery-z3-ge-z2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-apery-z3-ge-z2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Apéry ζ(3) Dominates Apéry ζ(2) Sequence A_n ≥ a_n. -/
noncomputable def lemma_w12_apery_z3_ge_z2_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Nat.choose (n + k) k ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k) k) ^ 2

theorem target_lemma : lemma_w12_apery_z3_ge_z2_spec := by
  intro n
  apply Finset.sum_le_sum
  intro k _
  apply Nat.mul_le_mul_left
  rw [pow_two]
  by_cases h : Nat.choose (n+k) k = 0
  · rw [h,mul_zero]
  · simpa only [mul_one] using
      (Nat.mul_le_mul_left (Nat.choose (n+k) k) (show 1 ≤ Nat.choose (n+k) k by omega))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
