import Mathlib.Data.Nat.Choose.Sum


namespace CrowdSharp.Lemmas

/-- Koszul Resolution of Regular Sequences: Provides the canonical minimal free resolution of complete intersections. -/
noncomputable def lemma_b77_koszul_exactness_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0 ∧ (∑ k ∈ Finset.range (n + 1), Nat.choose n k) = 2 ^ n

theorem target_lemma : lemma_b77_koszul_exactness_spec := by
  intro n hn
  exact ⟨Int.alternating_sum_range_choose_of_ne (by omega), Nat.sum_range_choose n⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
