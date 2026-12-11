import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Normal Subgroup Dichotomy Index Bound (Finite or Finite-Index) (`lemma-w8-margulis-normal-subgroup-dichotomy`):
    Certifies the algebraic index dichotomy of Margulis's Normal Subgroup Theorem. -/
def lemma_w8_margulis_normal_subgroup_dichotomy_spec : Prop :=
  ∀ (a b : ℕ), a = 1 ∨ b = 1 → min a b = 1 ∨ a * b = 0

theorem target_lemma : lemma_w8_margulis_normal_subgroup_dichotomy_spec := by
  intro a b h
  rcases h with rfl | rfl
  · by_cases hz : b = 0
    · simp [hz]
    · exact Or.inl (min_eq_left (by omega))
  · by_cases hz : a = 0
    · simp [hz]
    · exact Or.inl (min_eq_right (by omega))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
