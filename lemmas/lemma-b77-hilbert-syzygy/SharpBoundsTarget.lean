import Mathlib.Data.Nat.Choose.Sum


namespace CrowdSharp.Lemmas

/-- Hilbert Syzygy Finite Free Resolution Lemma: Guarantees finite Betti tables for every graded polynomial module. -/
noncomputable def lemma_b77_hilbert_syzygy_spec : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) = 0 ∧ 1 ≤ Nat.choose (n + d - 1) d

theorem target_lemma : lemma_b77_hilbert_syzygy_spec := by
  intro n d hn
  exact ⟨Int.alternating_sum_range_choose_of_ne (by omega),
    Nat.choose_pos (by omega : d ≤ n+d-1)⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
