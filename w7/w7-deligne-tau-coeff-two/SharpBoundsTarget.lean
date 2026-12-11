import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Leading Constant in Deligne's Ramanujan–Petersson Bound (|τ(p)| ≤ C p^{11/2}, Exact C = 2) (`w7-deligne-tau-coeff-two`):
    Since the two Frobenius eigenvalues each have modulus p^{11/2}, their sum has modulus ≤ 2 p^{11/2}, tight by Sato–Tate. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
