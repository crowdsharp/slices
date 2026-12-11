import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pascal Diagonal Difference Identity (C(k + 1, r + 1) − C(k, r + 1) = C(k, r)) (`lemma-pascal-diagonal-difference-telescope`): Isolates Pascal's recurrence in telescoping form C(k + 1, r + 1) − C(k, r + 1) = C(k, r) for all k, r ∈ ℕ. -/
def lemma_pascal_diagonal_difference_telescope_spec : Prop :=
  ∀ k r : ℕ, Nat.choose (k + 1) (r + 1) - Nat.choose k (r + 1) = Nat.choose k r

theorem target_lemma : lemma_pascal_diagonal_difference_telescope_spec := by
  intro k r
  rw [Nat.choose_succ_succ']
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
