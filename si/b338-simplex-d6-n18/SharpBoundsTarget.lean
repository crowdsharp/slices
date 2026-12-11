import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 6-Simplex Figurate Number C(18+5, 6) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (18 + 5) 6) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (100947) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
