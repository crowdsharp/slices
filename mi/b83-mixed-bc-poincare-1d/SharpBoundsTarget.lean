import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Sharp mixed-BC 1D Poincaré constant `4 / Real.pi ^ 2 ≤ C` (`≈ 0.405285`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := 4 / Real.pi ^ 2
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (p ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (405284735 / 1000000000) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have h₀ := Real.pi_gt_d20
  have hsq : (3.14159265358979323846 : ℝ)^2 ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) h₀.le 2
  apply (div_le_iff₀ (by positivity : 0 < Real.pi^2)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by norm_num : 0 ≤ (405284735:ℝ)/1000000000))
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
