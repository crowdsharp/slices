import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 7-Simplex Figurate Number C(16+6, 7) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (16 + 6) 7) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (170544) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
