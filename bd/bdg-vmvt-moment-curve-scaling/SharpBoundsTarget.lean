import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Asymptotic Quadratic Scaling of VMVT Critical Exponent (s_k / k² ≥ C = 1/2) (`bdg-vmvt-moment-curve-scaling`):
    Sharp asymptotic lower ratio s_k / k² = (k+1)/(2k) > 1/2 for all k ≥ 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k → C ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) / ((k : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  intro k hk
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [kp.le]
end SharpBounds

#print axioms SharpBounds.target_bound
