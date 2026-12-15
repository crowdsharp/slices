import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 7-Simplex Figurate Number C(50+6, 7) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (50 + 6) 7) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (231917400 : ℝ) := by norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
