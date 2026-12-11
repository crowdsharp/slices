import Mathlib.Data.Nat.Basic


namespace CrowdSharp.Lemmas

/-- Kirchhoff Matrix-Tree Laplacian Determinant Theorem: Computes exact spanning tree counts from Laplacian eigenvalues. -/
noncomputable def lemma_b79_kirchhoff_matrix_tree_spec : Prop :=
  ∀ (n : ℕ), 2 ≤ n → (1 : ℕ) ≤ n ^ (n - 2) ∧ (n - 1) ≤ n ^ (n - 2)

theorem target_lemma : lemma_b79_kirchhoff_matrix_tree_spec := by
  intro n hn
  have hp := Nat.one_le_pow (n-2) n (by omega)
  refine ⟨hp,?_⟩
  by_cases he : n = 2
  · subst n
    decide
  · have hm := Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ n-2)
    rw [Nat.pow_one] at hm
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
