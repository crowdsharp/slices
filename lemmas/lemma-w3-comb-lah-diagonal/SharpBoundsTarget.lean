import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Diagonal Lah Number L(n, n) = 1 for n ≥ 1. -/
noncomputable def lemma_w3_comb_lah_diagonal_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose (n - 1) (n - 1) * Nat.factorial n / Nat.factorial n = 1

theorem target_lemma : lemma_w3_comb_lah_diagonal_spec := by
  intro n _
  rw [Nat.choose_self, Nat.one_mul, Nat.div_self (Nat.factorial_pos n)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
