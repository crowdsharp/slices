import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Weyl Symmetric Largest-Eigenvalue Perturbation Lipschitz Factor (|λ_max(A+E) − λ_max(A)| ≤ C · ‖E‖) (`weyl-symmetric-rayleigh-perturbation-factor`):
    Exact sharp Lipschitz constant C = 1 in Weyl's extremal Rayleigh perturbation inequality. -/
def WeylSymmetricRayleighPerturbationFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A E : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (M : ℝ),
    1 ≤ n → 0 ≤ M →
    (∑ i : Fin n, (u i) ^ 2 = 1) →
    (∑ i : Fin n, (v i) ^ 2 = 1) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      |∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j| ≤ M) →
    |(∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j) -
     (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)| ≤ C * M

end SharpBounds

namespace SharpBounds
private theorem expandQ {n : ℕ} (A E : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i,∑ j,x i*(A i j+E i j)*x j) = (∑ i,∑ j,x i*A i j*x j)+(∑ i,∑ j,x i*E i j*x j) := by
  simp only [mul_add,add_mul,Finset.sum_add_distrib]

theorem target_bound : WeylSymmetricRayleighPerturbationFactorBound (1) := by
  intro n A E u v m hn hm hu hv ha hb hE
  have l := ha v hv
  have r := hb u hu
  have leu := (abs_le.mp (hE u hu)).2
  have gev := (abs_le.mp (hE v hv)).1
  rw [expandQ,expandQ] at l
  rw [one_mul,expandQ,abs_le]
  constructor <;> linarith
end SharpBounds

#print axioms SharpBounds.target_bound
