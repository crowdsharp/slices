import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- First Newton step for `√2` from `x₀ = 3/2`: `|(3/2 + 2/(3/2))/2 - √2| ≤ C` (`≈ 0.002453`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x₀ : ℝ := 3 / 2
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (|(x₀ + 2 / x₀) / 2 - Real.sqrt 2| ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2453104293572/1000000000000000) := by
  constructor
  · simp
  · have hlo : (17/12 - 2453104293572/1000000000000000:ℝ) ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hhi : Real.sqrt 2 ≤ (17/12:ℝ) :=
      (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi]

end SharpBounds

#print axioms SharpBounds.target_bound
