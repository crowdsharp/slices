import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Minimum Word Length of a Hypothetical Kervaire–Laudenbach Trivializing Relator (C = 9) (`w8-kervaire-laudenbach-exp-sum`):
    Klyachko (1993) proved the conjecture whenever G is torsion-free; for arbitrary G, small t-lengths up to 8 are ruled out. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 9

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
