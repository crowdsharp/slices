import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Pascal Binomial Symmetry C(n, k) = C(n, n - k). -/
noncomputable def lemma_comb_pascal_symmetry_spec : Prop :=
  ∀ n k : ℕ, k ≤ n → Nat.choose n k = Nat.choose n (n - k)

theorem target_lemma : lemma_comb_pascal_symmetry_spec := by
  intro n k hk
  exact (Nat.choose_symm hk).symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
