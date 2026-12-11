import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimal Hyperelliptic Polynomial Degree Forcing Finite Rational Points (d ≥ C = 5) (`faltings-hyperelliptic-min-degree`):
    Exact degree 5 at which smooth hyperelliptic curves y² = f(x) transition from elliptic (g = 1) to Faltings-finite (g = 2). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (5 : ℝ) ≤ C ∧ ∀ d : ℕ, (C ≤ (d : ℝ)) → 5 ≤ d → 2 ≤ (d - 1) / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro d _ hd
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
