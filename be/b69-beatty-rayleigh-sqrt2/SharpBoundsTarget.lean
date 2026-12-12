import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- `√2` Beatty complementarity `|1/√2 + 1/(2 + √2) - 1| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := Real.sqrt 2
  (∑ j ∈ Finset.range 5, (1 : ℕ)) = 5 ∧
  (|1 / r + 1 / (2 + r) - 1| ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  refine ⟨by simp, ?_⟩
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpos' : 0 < 2 + Real.sqrt 2 := by linarith
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : 1/Real.sqrt 2 + 1/(2+Real.sqrt 2) = 1 := by
    field_simp [hpos.ne',hpos'.ne']
    nlinarith only [hs]
  change |1/Real.sqrt 2 + 1/(2+Real.sqrt 2) - 1| ≤ 0
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
