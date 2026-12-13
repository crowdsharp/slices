import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_delannoy_ge_binom_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_delannoy_ge_binom_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-delannoy-ge-binom`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-delannoy-ge-binom/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Central Delannoy Dominates Central Binomial: D(n,n) ≥ C(2n,n). -/
noncomputable def lemma_w2_comb_delannoy_ge_binom_spec : Prop :=
  ∀ n : ℕ, Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (n + 1), Nat.choose n k * Nat.choose (n + k) k

theorem target_lemma : lemma_w2_comb_delannoy_ge_binom_spec := by
  intro n
  rw [← Nat.sum_range_choose_sq]
  apply Finset.sum_le_sum
  intro k _
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k (Nat.le_add_right n k))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
