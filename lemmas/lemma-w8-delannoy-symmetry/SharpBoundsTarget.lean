import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Delannoy Number Symmetry D(m, n) = D(n, m). -/
noncomputable def lemma_w8_delannoy_symmetry_spec : Prop :=
  ∀ m n : ℕ, ∑ k ∈ Finset.range (min m n + 1), Nat.choose m k * Nat.choose n k * 2 ^ k = ∑ k ∈ Finset.range (min n m + 1), Nat.choose n k * Nat.choose m k * 2 ^ k

theorem target_lemma : lemma_w8_delannoy_symmetry_spec := by
  intro m n
  rw [min_comm m n]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_comm (Nat.choose m k) (Nat.choose n k)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
