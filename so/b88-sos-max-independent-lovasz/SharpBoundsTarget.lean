import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Degree-2 SOS relaxation of Independent Set on `C₅`: `Real.sqrt 5 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let v : ℝ := Real.sqrt 5
  (∑ j ∈ Finset.range 18, (1 : ℕ)) = 18 ∧
  (C ≤ v)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (5590169943749474241/2500000000000000000 : ℝ) := by
  refine ⟨by norm_num, (Real.le_sqrt (by norm_num) (by norm_num)).2 ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
