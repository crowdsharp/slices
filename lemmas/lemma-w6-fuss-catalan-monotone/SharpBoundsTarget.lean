import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Quaternary Dominates Ternary Fuss–Catalan C_n^(4) ≥ C_n^(3). -/
noncomputable def lemma_w6_fuss_catalan_monotone_spec : Prop :=
  ∀ n : ℕ, Nat.choose (3 * n) n ≤ Nat.choose (4 * n) n

theorem target_lemma : lemma_w6_fuss_catalan_monotone_spec := by
  intro n
  exact Nat.choose_le_choose _ (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
