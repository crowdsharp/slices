import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0895-w16-knn-hyperwiener-mid`) feeding `summit-w16-knn-hyperwiener-mid` (Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) Mid-Scale Envelope Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 35/23) -/
def w10_s0b_0895_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((35 : ℝ) / (23 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((70 : ℝ) / (23 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w10_s0b_0895_spec := by
  intro n x
  have row (i : Fin n) :
      (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * x i ^ 2 - (2 * x i) * (∑ j : Fin n, x j) + (∑ j : Fin n, x j ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have cross : (∑ i : Fin n, (2 * x i) * (∑ j : Fin n, x j)) =
      2 * (∑ i : Fin n, x i) ^ 2 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, cross, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
