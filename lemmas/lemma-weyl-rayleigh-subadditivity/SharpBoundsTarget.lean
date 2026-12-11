import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pointwise Unit-Sphere Rayleigh Perturbation Decomposition (`lemma-weyl-rayleigh-subadditivity`): Separates the bilinear perturbation xᵀ(A+E)x − xᵀAx = xᵀEx on the unit sphere to establish Weyl's two-sided extremal shift. -/
def lemma_weyl_rayleigh_subadditivity_spec : Prop :=
  ∀ (n : ℕ) (A E : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (M : ℝ),
    (∑ i : Fin n, (x i) ^ 2 = 1) →
    (∀ y : Fin n → ℝ, (∑ i : Fin n, (y i) ^ 2 = 1) →
      |∑ i : Fin n, ∑ j : Fin n, y i * E i j * y j| ≤ M) →
    |(∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) -
     (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j)| ≤ M

private theorem expandQ {n : ℕ} (A E : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i,∑ j,x i*(A i j+E i j)*x j) = (∑ i,∑ j,x i*A i j*x j)+(∑ i,∑ j,x i*E i j*x j) := by
  simp only [mul_add,add_mul,Finset.sum_add_distrib]

theorem target_lemma : lemma_weyl_rayleigh_subadditivity_spec := by
  intro n A E x M hx h
  rw [expandQ,add_sub_cancel_left]
  exact h x hx
  

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
