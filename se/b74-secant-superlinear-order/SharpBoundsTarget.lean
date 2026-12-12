import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Secant method convergence order `(1 + √5) / 2 ≥ C` (`≈ 1.618034`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (C ≤ p)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (161803398874989/100000000000000) := by
  constructor
  · simp
  · have h : (223606797749978/100000000000000:ℝ) ≤ Real.sqrt 5 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
