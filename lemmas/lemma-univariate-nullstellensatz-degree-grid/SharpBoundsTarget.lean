import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Push

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Univariate Combinatorial Nullstellensatz Base Case (deg(P) ≤ t, coeff_t(P) ≠ 0, |S| > t ⇒ ∃ s ∈ S, P(s) ≠ 0) (`lemma-univariate-nullstellensatz-degree-grid`): A non-zero univariate polynomial P ∈ ℝ[X] of degree ≤ t has at most t roots in ℝ, so it cannot vanish on all |S| ≥ t + 1 distinct points of S. -/
def lemma_univariate_nullstellensatz_degree_grid_spec : Prop :=
  ∀ (t : ℕ) (P : Polynomial ℝ) (S : Finset ℝ),
    P.natDegree ≤ t → P.coeff t ≠ 0 → t < S.card →
    ∃ s ∈ S, P.eval s ≠ 0

theorem target_lemma : lemma_univariate_nullstellensatz_degree_grid_spec := by
  intro t P S hdeg nonzero large
  by_contra! h
  have hp : P≠0 := by intro e; subst P; simp at nonzero
  have incl : S.val ⊆ P.roots := by
    intro x hx
    exact (Polynomial.mem_roots hp).mpr (h x hx)
  have bound := Polynomial.card_le_degree_of_subset_roots incl
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
