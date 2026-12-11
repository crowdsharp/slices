import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Quaternary Fuss–Catalan Number C_5^(4) (n = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 5) 5) / (3 * 5 + 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (969) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
