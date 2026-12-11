import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Ternary Fuss–Catalan Number C_8^(3) (n = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (3 * 8) 8) / (2 * 8 + 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (43263) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
