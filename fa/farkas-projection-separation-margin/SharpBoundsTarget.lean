import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Farkas Conic-Projection Dual Separation Margin (⟨b, −r⟩ ≤ −C · ‖r‖₂²) (`farkas-projection-separation-margin`):
    Exact constant C = 1 in <b, -r> <= -C * ||r||_2^2 for conic projection residuals. -/
def FarkasProjectionSeparationMarginBound (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x_hat : Fin n → ℝ),
    (∑ j : Fin n, x_hat j * (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) = 0) →
    (∑ i : Fin m, b i * (-(b i - ∑ j : Fin n, A i j * x_hat j))) ≤
      -C * (∑ i : Fin m, (b i - ∑ j : Fin n, A i j * x_hat j) ^ 2)

end SharpBounds

namespace SharpBounds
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

theorem target_bound : FarkasProjectionSeparationMarginBound (1) := by
  intro m n A b x h
  simp only [mul_neg,Finset.sum_neg_distrib,residualEq A b x h,neg_mul,one_mul,le_refl]
end SharpBounds

#print axioms SharpBounds.target_bound
