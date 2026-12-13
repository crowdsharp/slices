import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hockey-Stick Column 12 Sum through n = 54 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 12 54, ((Nat.choose k 12) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1451182990950 : ℝ) := by
  unfold target_pred
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
