import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1108-kotzig-perfect-one-factorization`) feeding `summit-kotzig-perfect-one-factorization` (Kotzig's Perfect 1-Factorization Conjecture for Even Complete Graphs K_{2n}):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 2/6) -/
def w10_s0b_1108_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((2 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((4 : ℝ) / (6 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

private theorem pairwise_energy (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2) := by
  have row (i : Fin n) :
      (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * (x i)^2 + (∑ j : Fin n, (x j)^2) -
          (2 * x i) * (∑ j : Fin n, x j) := by
    have expand (j : Fin n) :
        (x i - x j)^2 = (x i)^2 + (x j)^2 - (2 * x i) * x j := by ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [row, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


theorem target_lemma : w10_s0b_1108_spec := by
  intro n x
  rw [pairwise_energy]
  ring

#print axioms target_lemma
end CrowdSharp.Lemmas
