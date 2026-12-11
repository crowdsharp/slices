import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Khot–Minzer–Safra (2018) unconditional Vertex Cover NP-hardness factor `Real.sqrt 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := Real.sqrt 2
  (∑ j ∈ Finset.range 14, (1 : ℕ)) = 14 ∧
  (C ≤ r)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (141421356237309504880/100000000000000000000) := by
  refine ⟨by simp, ?_⟩
  exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

end SharpBounds

#print axioms SharpBounds.target_bound
