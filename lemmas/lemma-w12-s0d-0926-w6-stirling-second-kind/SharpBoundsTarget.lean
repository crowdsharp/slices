import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0926-w6-stirling-second-kind`) feeding `summit-w6-stirling-second-kind` (Stirling Numbers of the Second Kind S(n, k) Set-Partition Summit):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 25/24) -/
def w12_s0d_0926_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((25 : ℝ) / (24 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((50 : ℝ) / (24 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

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

theorem target_lemma : w12_s0d_0926_spec := by
  intro n x
  rw [pairwiseSquares]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
