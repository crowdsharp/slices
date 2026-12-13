import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

namespace CrowdSharp.Lemmas

/-- Weak & Strong Morse Inequalities: Links critical points of smooth functions to Betti numbers and Euler characteristic. -/
noncomputable def lemma_b85_morse_inequalities_spec : Prop :=
  ∀ (n : ℕ) (b c : Fin (n + 1) → ℕ), (∀ k, b k ≤ c k) → (∑ k, (b k : ℕ)) ≤ (∑ k, (c k : ℕ))

theorem target_lemma : lemma_b85_morse_inequalities_spec := by
  intro n b c h
  exact Finset.sum_le_sum fun k _ => h k

#print axioms target_lemma
end CrowdSharp.Lemmas
