import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Conic Projection KKT Residual Identity ⟨b, b − A x̂⟩ = ‖b − A x̂‖₂² (`lemma-farkas-kkt-projection-separator`): Orthogonality of the conic projection point A x̂ and residual r = b − A x̂ yields ⟨b, r⟩ = ‖r‖₂², giving the explicit separating dual certificate y = −r. -/
def lemma_farkas_kkt_projection_separator_spec : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x_hat : Fin n → ℝ),
    (∑ j : Fin n, x_hat j * (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) = 0) →
    (∑ i : Fin m, b i * (b i - ∑ j : Fin n, A i j * x_hat j)) =
      ∑ i : Fin m, (b i - ∑ j : Fin n, A i j * x_hat j) ^ 2

private theorem dualPair {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i, (∑ j, A i j*x j)*y i) = ∑ j, x j*(∑ i, A i j*y i) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl
private theorem residualEq {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (h : ∑ j, x j*(∑ i, A i j*(b i-∑ k, A i k*x k)) = 0) :
    (∑ i, b i*(b i-∑ k, A i k*x k)) = ∑ i, (b i-∑ k, A i k*x k)^2 := by
  let r i := b i-∑ k, A i k*x k
  have h0 : ∑ i, (∑ k, A i k*x k)*r i=0 := (dualPair A x r).trans h
  have hi i : b i*r i = r i^2 + (∑ k, A i k*x k)*r i := by dsimp [r]; ring
  change ∑ i, b i*r i = ∑ i, r i^2
  simp only [hi,Finset.sum_add_distrib,h0,add_zero]

theorem target_lemma : lemma_farkas_kkt_projection_separator_spec := by
  exact fun _ _ => residualEq

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
