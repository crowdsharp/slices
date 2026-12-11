import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_laplacian_quadratic_form_edge_squares/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Graph Laplacian Quadratic Form Sum-of-Edge-Differences Identity (xᵀ L x = ∑_{i<j} A_{ij} (x_i − x_j)²) (`lemma-laplacian-quadratic-form-edge-squares`): Proves the fundamental Dirichlet energy identity 2 (∑_i d_i x_i² − ∑_{i,j} A_{ij} x_i x_j) = ∑_{i,j} A_{ij} (x_i − x_j)² ≥ 0 for every symmetric nonnegative weight matrix A. -/
def lemma_laplacian_quadratic_form_edge_squares_spec : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ),
    (∀ i j : Fin n, A i j = A j i) →
    2 * ((∑ i : Fin n, (∑ j : Fin n, A i j) * ((x i) ^ 2)) - (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j)) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * ((x i - x j) ^ 2)

theorem target_lemma : lemma_laplacian_quadratic_form_edge_squares_spec := by
  intro n A x hA
  have hsym : (∑ i : Fin n, ∑ j : Fin n, A i j * (x j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (A i j * (x i) ^ 2 + A i j * (x j) ^ 2 - 2 * (A i j * x i * x j)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, hsym]
      have he : (∑ i : Fin n, (∑ j : Fin n, A i j) * (x i) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, A i j * (x i) ^ 2 := by
        simp only [Finset.sum_mul]
      rw [he]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
