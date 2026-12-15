import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fifth Discrete Lagrange Spectrum Constant L₅ = √(9 − 4/29²) ≥ C Below Accumulation Point 3 (`sqrt(9 - 4 / 29^2) = sqrt(7565) / 29 >= C  (299/100 = 2.99 -> sharp 2.99920719...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let m : ℕ := 29
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (C ≤ Real.sqrt (9 - (4 : ℝ) / ((m ^ 2 : ℕ) : ℝ)))


theorem target_bound : target_pred (2999207188146832 / 1000000000000000) := by
  unfold target_pred
  constructor
  · simp
  · apply Real.le_sqrt_of_sq_le
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
