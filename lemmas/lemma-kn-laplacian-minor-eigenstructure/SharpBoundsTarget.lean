import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kn_laplacian_minor_eigenstructure/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Complete Graph Laplacian Minor Inverse Identity ((n I_{n−1} − J_{n−1})(I_{n−1} + J_{n−1}) = n I_{n−1}) (`lemma-kn-laplacian-minor-eigenstructure`): Since J_{n−1}² = (n − 1) J_{n−1}, multiplying M = n I_{n−1} − J_{n−1} by I_{n−1} + J_{n−1} cancels J_{n−1} completely to yield n I_{n−1}! -/
def lemma_kn_laplacian_minor_eigenstructure_spec : Prop :=
  ∀ m : ℕ,
    let n : ℤ := (m : ℤ) + 2
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      fun i j => if i = j then (n - 1) else (-1)
    let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      fun i j => if i = j then 2 else 1
    M * R = Matrix.diagonal (fun _ => n)

theorem target_lemma : lemma_kn_laplacian_minor_eigenstructure_spec := by
  intro m n M R
  ext i j
  rw [Matrix.mul_apply]
  have hR : (∑ k : Fin (m + 1), R k j) = n := by
    calc
      _ = ∑ k : Fin (m + 1), ((if k = j then 1 else 0) + 1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = j <;> simp only [R, h, ite_true, ite_false, zero_add, one_add_one_eq_two]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one, n]
        ring
  calc
    _ = (∑ k : Fin (m + 1), if i = k then n * R k j else 0) - ∑ k : Fin (m + 1), R k j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : i = k <;> simp only [M, h, ite_true, ite_false] <;> ring
    _ = n * R i j - n := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hR]
    _ = _ := by
      rw [Matrix.diagonal_apply]
      by_cases h : i = j <;> simp only [R, h, ite_true, ite_false, mul_one, sub_self] <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
