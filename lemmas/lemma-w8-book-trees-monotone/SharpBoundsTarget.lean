import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Book Spanning Trees Monotonicity τ(B_n) ≤ τ(B_{n+1}). -/
noncomputable def lemma_w8_book_trees_monotone_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 2) * 2 ^ (n - 1) ≤ (n + 3) * 2 ^ n

theorem target_lemma : lemma_w8_book_trees_monotone_spec := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ]
  exact Nat.mul_le_mul (by omega) (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
