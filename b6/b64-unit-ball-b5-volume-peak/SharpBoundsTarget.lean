import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Peak unit ball volume in ℝ⁵: `8π²/15 ≥ C` (`C ≈ 5.26378`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ (8 * Real.pi ^ 2 / 15) * r ^ 5)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1315947253478581/250000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) Real.pi_gt_d20.le 2]
end SharpBounds

#print axioms SharpBounds.target_bound
