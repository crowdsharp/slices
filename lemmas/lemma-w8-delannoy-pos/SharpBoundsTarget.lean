import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Delannoy Positivity D(m, n) ≥ 1. -/
noncomputable def lemma_w8_delannoy_pos_spec : Prop :=
  ∀ m n : ℕ, 1 ≤ ∑ k ∈ Finset.range (min m n + 1), Nat.choose m k * Nat.choose n k * 2 ^ k

theorem target_lemma : lemma_w8_delannoy_pos_spec := by
  intro m n
  have h := Finset.single_le_sum (s:=Finset.range (min m n+1))
    (f:=fun k => Nat.choose m k * Nat.choose n k * 2^k) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (min m n+1) by simp)
  simpa using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
