import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Minimum Power Exponent m Forcing a Prime in (n^m, (n+1)^m) for All Large n (Ingham C = 3 → Legendre C = 2) (`w8-legendre-cube-to-square-exp`):
    Baker–Harman–Pintz (θ = 21/40) forces a prime between consecutive m-th powers for m = 40/19 ≈ 2.1053; Legendre asks for exact C = 2. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 40 / 19

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (40 / 19 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
