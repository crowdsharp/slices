import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Unconditional Consecutive Prime Gap Power Exponent (p_{n+1} − p_n ≪ p_n^C, BHP C = 21/40 = 0.525) (`w8-cramer-prime-gap-power-exp`):
    Baker–Harman–Pintz (2001) proved θ = 0.525 = 21/40 unconditionally; Cramér's conjecture requires θ = 0 (polylogarithmic). -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 21 / 40

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (21 / 40 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
