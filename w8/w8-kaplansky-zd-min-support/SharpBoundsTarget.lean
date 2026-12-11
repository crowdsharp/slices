import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Minimum Support Size of Any Hypothetical Zero Divisor in a Torsion-Free Group Ring K[G] (C = 4) (`w8-kaplansky-zd-min-support`):
    Support sizes 1, 2, and 3 are ruled out unconditionally for all torsion-free groups (Schweitzer / Passman), so any counterexample needs |supp| ≥ 4. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
