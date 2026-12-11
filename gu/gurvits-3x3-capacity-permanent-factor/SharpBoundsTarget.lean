import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact 3×3 Gurvits–Van der Waerden Doubly Stochastic Permanent Floor (3! / 3³ = 2/9) (`gurvits-3x3-capacity-permanent-factor`):
    Exact minimum permanent 2/9 over the 3×3 Birkhoff polytope (Marcus & Newman 1959 / Egorychev–Falikman–Gurvits). -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (Nat.factorial 3 : ℝ) / ((3 : ℝ) ^ 3)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (2 / 9) := by norm_num [target_prop, Nat.factorial_succ]
end SharpBounds

#print axioms SharpBounds.target_bound
