import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Higher-Power Pillai Separation min_{2≤x≤20, 2≤y≤12} |3^x − 7^y| ≥ C (Exact 22 at |7² − 3³| = 49 − 27) (`min_{2 <= x <= 20, 2 <= y <= 12} |3^x - 7^y| >= C  (4 -> sharp 22)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 2 20, ∀ y ∈ Finset.Icc 2 12, C ≤ |((3 ^ x : ℕ) : ℝ) - ((7 ^ y : ℕ) : ℝ)|

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (22) := by
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_Icc.mp hb
  interval_cases a <;> interval_cases b <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
