import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Bohr–Landau Vertical Line Infimum inf_{t∈ℝ} |ζ(2 + it)| = ζ(4) / ζ(2) = π² / 15 ≥ C (`zeta(4) / zeta(2) = pi^2 / 15 >= C  (13/20 -> sharp pi^2/15 ≈ 0.6579736...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.pi ^ 2 / 15
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ u)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (328986813369645287/500000000000000000 : ℝ) := by
  refine ⟨by decide +kernel, ?_⟩
  have hc := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (show 0 ≤ Real.pi by positivity)
  have hc' := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (show (0 : ℝ) ≤ 3.14159265358979323846 by norm_num)
  nlinarith only [hc,hc']
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
