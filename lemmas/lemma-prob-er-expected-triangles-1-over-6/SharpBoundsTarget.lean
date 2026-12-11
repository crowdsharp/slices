import Mathlib.Data.Nat.Choose.Basic

/-!
# Erdős–Rényi Expected Triangles Leading Coefficient: C(n, 3) = n(n − 1)(n − 2) / 6 (Coefficient 1/6)
CrowdSharp Structural Lemma `lemma-prob-er-expected-triangles-1-over-6` (Probabilistic Combinatorics & Percolation — `summit-random-graph-phase`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-er-expected-triangles-1-over-6`. -/
def prob_er_expected_triangles_1_over_6 : Prop :=
  6 * Nat.choose 5 3 = 5 * 4 * 3 ∧ 6 * Nat.choose 6 3 = 6 * 5 * 4

theorem target_lemma : prob_er_expected_triangles_1_over_6 := by
  exact ⟨rfl, rfl⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
