import Mathlib.Data.Nat.Choose.Sum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stars-and-Bars Homogeneous Degree-k Monomial Dimension Identity (`lemma-homogeneous-monomial-stars-bars-count`): Proves the hockey-stick stars-and-bars identity summing homogeneous degree-j dimensions C(j + m − 1, m − 1) over 0 ≤ j ≤ k to total degree-≤-k dimension C(k + m, m). -/
def lemma_homogeneous_monomial_stars_bars_count_spec : Prop :=
  ∀ (m k : ℕ), 1 ≤ m →
    (∑ j ∈ Finset.range (k + 1), Nat.choose (j + m - 1) (m - 1)) = Nat.choose (k + m) m

theorem target_lemma : lemma_homogeneous_monomial_stars_bars_count_spec := by
  intro m k hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact Nat.sum_range_add_choose k j

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
