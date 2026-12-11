import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Mod-6 Square Injectivity Lemma ((6m − 1)² = (6n − 1)² ⟹ m = n over ℤ) (`lemma-mod6-square-equality-injective`): Proves that ℤ → ℤ, m ↦ (6m − 1)² is globally injective across ALL integers m ∈ ℤ because 6(m + n) = 2 has no integer solution. -/
def lemma_mod6_square_equality_injective_spec : Prop :=
  ∀ m n : ℤ, (6 * m - 1) ^ 2 = (6 * n - 1) ^ 2 → m = n

theorem target_lemma : lemma_mod6_square_equality_injective_spec := by
  intro m n h
  have hzero : ((6 * m - 1) - (6 * n - 1)) * ((6 * m - 1) + (6 * n - 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hzero with he | he <;> omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
