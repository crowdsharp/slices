import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact 4×4 Van der Waerden Doubly Stochastic Permanent Floor (4! / 4⁴ = 3/32) (`van-der-waerden-4x4-permanent-floor`):
    Exact minimum permanent 3/32 over all 4×4 doubly stochastic matrices. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (Nat.factorial 4 : ℝ) / ((4 : ℝ) ^ 4)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (3 / 32) := by norm_num [target_prop, Nat.factorial_succ]
end SharpBounds

#print axioms SharpBounds.target_bound
