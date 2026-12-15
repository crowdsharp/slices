import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Total Binomial Row Sum ∑_{k=0}^n C(n, k) = 2^n. -/
noncomputable def lemma_comb_binomial_sum_pow2_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n

theorem target_lemma : lemma_comb_binomial_sum_pow2_spec := by
  intro n
  exact Nat.sum_range_choose n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
