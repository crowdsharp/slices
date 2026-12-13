import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0259-w6-stirling-second-kind`) feeding `summit-w6-stirling-second-kind` (Stirling Numbers of the Second Kind S(n, k) Set-Partition Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 14/8) -/
def w10_s0b_0259_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((14 : ℝ) / (8 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((28 : ℝ) / (8 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

private theorem pairwiseSquares (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i-x j)^2) =
      2*((n : ℝ)*(∑ i, (x i)^2)-(∑ i, x i)^2) := by
  have h1 : (∑ i : Fin n, ∑ _ : Fin n, (x i)^2) = (n : ℝ) * ∑ i, (x i)^2 := by
    simp [Finset.mul_sum, nsmul_eq_mul]
  have h2 : (∑ _ : Fin n, ∑ j : Fin n, (x j)^2) = (n : ℝ) * ∑ j, (x j)^2 := by
    simp [nsmul_eq_mul]
  have hc : (∑ i : Fin n, ∑ j : Fin n, 2*x i*x j) = 2*(∑ i, x i)^2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1,h2,hc]
  ring

theorem target_lemma : w10_s0b_0259_spec := by
  intro n x
  rw [pairwiseSquares]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
