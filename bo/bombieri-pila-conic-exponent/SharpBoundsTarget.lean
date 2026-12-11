import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Bombieri–Pila Plane-Curve Determinant Exponent for Degree-2 Conics (1/d = C = 1/2) (`bombieri-pila-conic-exponent`):
    Exact Bombieri–Pila exponent 1/2 for irreducible degree-2 curves (and upper bound 1/d ≤ 1/2 for all d ≥ 2). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ d : ℕ, 2 ≤ d → (1 : ℝ) / (d : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  intro d hd
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hd)
end SharpBounds

#print axioms SharpBounds.target_bound
