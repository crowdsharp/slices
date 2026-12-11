import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Ternary Fuss–Catalan Number C_11^(3) (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (3 * 11) 11) / (2 * 11 + 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8414640) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
