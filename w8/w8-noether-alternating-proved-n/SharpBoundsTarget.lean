import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Highest Alternating Degree n With ℂ(x₁,...,x_n)^{A_n} Proved Rational (Maeda C = 5; A₆ Open) (`w8-noether-alternating-proved-n`):
    Rationality of ℂ(x₁,...,x_n)^{A_n} is known for n ≤ 5 (Maeda 1989 even over ℚ), while n = 6 is the smallest open alternating group. -/
def target_pred (C : ℝ) : Prop := (5 : ℝ) ≤ C ∧ C ≤ 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
