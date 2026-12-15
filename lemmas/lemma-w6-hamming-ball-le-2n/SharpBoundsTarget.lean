import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Hamming Ball Volume Upper Bound V₂(n, t) ≤ 2^n. -/
noncomputable def lemma_w6_hamming_ball_le_2n_spec : Prop :=
  ∀ n t : ℕ, t ≤ n → ∑ j ∈ Finset.range (t + 1), Nat.choose n j ≤ 2 ^ n

theorem target_lemma : lemma_w6_hamming_ball_le_2n_spec := by
  intro n t ht
  rw [← Nat.sum_range_choose]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.succ_le_succ ht)
  · intro j h₁ h₂
    exact Nat.zero_le _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
