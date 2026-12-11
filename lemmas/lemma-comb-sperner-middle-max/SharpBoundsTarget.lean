import Mathlib.Data.Nat.Choose.Basic


namespace CrowdSharp.Lemmas

/-- Middle Binomial Layer Dominates All Layers C(n, k) ≤ C(n, ⌊n/2⌋). -/
noncomputable def lemma_comb_sperner_middle_max_spec : Prop :=
  ∀ n k : ℕ, Nat.choose n k ≤ Nat.choose n (n / 2)

theorem target_lemma : lemma_comb_sperner_middle_max_spec := by
  intro n k
  exact Nat.choose_le_middle k n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
