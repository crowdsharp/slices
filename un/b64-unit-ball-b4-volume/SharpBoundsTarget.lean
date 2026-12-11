import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Unit 4-ball volume `π² / 2 ≥ C` (`C ≈ 4.93480`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1
  (∑ j ∈ Finset.range 12, (1 : ℕ)) = 12 ∧
  (C ≤ (Real.pi ^ 2 / 2) * r ^ 4)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4934802200544679/1000000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) Real.pi_gt_d20.le 2]
end SharpBounds

#print axioms SharpBounds.target_bound
