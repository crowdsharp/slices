import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Boundary Narayana Value N(n, 1) = 1 for n ≥ 1. -/
noncomputable def lemma_w3_comb_narayana_k1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose n 1 * Nat.choose n 0 / n = 1

theorem target_lemma : lemma_w3_comb_narayana_k1_spec := by
  intro n hn
  rw [Nat.choose_one_right, Nat.choose_zero_right, Nat.mul_one, Nat.div_self (by omega)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
