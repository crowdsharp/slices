import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Proximal Cayley Reflector R = 2 Prox − I Squared Lipschitz Constant (‖Rx − Ry‖₂² ≤ C · ‖x − y‖₂²) (`cayley-reflector-lipschitz-const`):
    Exact sharp squared Lipschitz constant C = 1 of the Cayley reflection operator R = 2P - I of any firmly nonexpansive map. -/
def CayleyReflectorLipschitzConstBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (x y p q : Fin d → ℝ),
    ((∑ j : Fin d, (p j - q j) ^ 2) ≤ ∑ j : Fin d, (p j - q j) * (x j - y j)) →
    ((∑ j : Fin d, ((2 * p j - x j) - (2 * q j - y j)) ^ 2) ≤ C * ∑ j : Fin d, (x j - y j) ^ 2)

end SharpBounds

namespace SharpBounds
private theorem reflect_sq {d : ℕ} (x y p q : Fin d → ℝ) :
    (∑ j, ((2*p j-x j)-(2*q j-y j))^2) =
      4*(∑ j,(p j-q j)^2) - 4*(∑ j,(p j-q j)*(x j-y j)) + ∑ j,(x j-y j)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem target_bound : CayleyReflectorLipschitzConstBound (1) := by
  intro d x y p q h
  rw [one_mul,reflect_sq]
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
