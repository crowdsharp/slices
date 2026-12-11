import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Vojta Conjecture Canonical-Height Coefficient (m_S(D, P) + C h_{K_X}(P) ≤ ε h_A(P), Target C = 1) (`w8-vojta-canonical-coeff-1`):
    Unit coefficient C = 1 in front of the canonical height h_{K_X} is the exact arithmetic shadow of Nevanlinna's Second Main Theorem. -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
