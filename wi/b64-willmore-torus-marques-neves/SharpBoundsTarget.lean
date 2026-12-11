import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Marques–Neves Clifford torus Willmore energy threshold `2 * π^2 ≥ C` (`C ≈ 19.73920`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let w : ℝ := 2 * Real.pi ^ 2
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  (C ≤ w)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (19739208802178717/1000000000000000) := by
  constructor
  · simp
  · try simp only [one_pow,mul_one]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14159265358979323846) Real.pi_gt_d20.le 2]
end SharpBounds

#print axioms SharpBounds.target_bound
