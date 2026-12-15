import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Radius-1 Hamming Ball Identity V₂(n, 1) = n + 1. -/
noncomputable def lemma_w6_hamming_ball_t1_spec : Prop :=
  ∀ n : ℕ, ∑ j ∈ Finset.range 2, Nat.choose n j = n + 1

theorem target_lemma : lemma_w6_hamming_ball_t1_spec := by
  intro n
  simp [Finset.sum_range_succ, Nat.add_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
