import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Upper Exponential Base C in Diagonal Ramsey R(k, k) ≤ (C + o(1))^k (CGMS 3.9922, GNNW 3.7992) (`w7-cgms-ramsey-base-cap`):
    First exponential break below 4 by CGMS (3.9922), subsequently refined to 3.7992 by Gupta–Ndiaye–Norin–Wei. -/
def target_pred (C : ℝ) : Prop := (37992 / 10000 : ℝ) ≤ C ∧ C ≤ 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4749 / 1250) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
