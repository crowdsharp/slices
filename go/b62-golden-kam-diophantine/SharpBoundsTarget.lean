import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Golden mean KAM Diophantine constant `1 / √5 ≥ C` (`C ≈ 0.447213`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := 1 / Real.sqrt 5
  (∑ j ∈ Finset.range 26, (1 : ℕ)) = 26 ∧
  (C ≤ k)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (447213595/1000000000 : ℝ) := by
  refine ⟨by simp,?_⟩
  have hp : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  apply (le_div_iff₀ hp).mpr
  have hs : Real.sqrt (5:ℝ) ≤ (22360679775/10000000000:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans (by norm_num)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
