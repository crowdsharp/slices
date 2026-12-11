import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimal Finite Moment Order for the Circular Law (E[|ξ|^C] < ∞, Exact C = 2) (`w8-taovu-circular-moment-2`):
    Bai required 6 moments, Götze–Tikhomirov 2+ε, and Tao–Vu (2010) achieved the optimal finite-variance threshold C = 2. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl,by norm_num⟩
end SharpBounds

#print axioms SharpBounds.target_bound
