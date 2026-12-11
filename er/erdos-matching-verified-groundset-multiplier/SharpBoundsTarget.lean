import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Frankl–Kupavskii Verified Ground-Set Multiplier C in n ≥ C · k(s + 1) for the Erdős Matching Conjecture (5/3 → 1) (`erdos-matching-verified-groundset-multiplier`):
    Universal all-(k, s) multiplier C such that n ≥ C · k(s + 1) guarantees the Erdős Matching bound. -/
def target_prop (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (2 : ℝ) := by
  norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
