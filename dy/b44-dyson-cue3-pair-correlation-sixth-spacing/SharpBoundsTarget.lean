import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dyson Finite Circular Unitary Ensemble CUE₃ Pair-Correlation 1 − (sin(3π/6) / (3 sin(π/6)))² ≤ C (Exact 5 / 9) (`1 - (sin(3 * pi / 6) / (3 * sin(pi / 6)))^2 <= C  (2/3 -> sharp 5/9)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 1 / 6
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (1 - (Real.sin (3 * Real.pi * u) / (3 * Real.sin (Real.pi * u))) ^ 2 ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5/9) := by
  constructor
  · simp
  · rw [show 3 * Real.pi * (1/6) = Real.pi/2 by ring, Real.sin_pi_div_two,
      show Real.pi * (1/6) = Real.pi/6 by ring, Real.sin_pi_div_six]
    norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
