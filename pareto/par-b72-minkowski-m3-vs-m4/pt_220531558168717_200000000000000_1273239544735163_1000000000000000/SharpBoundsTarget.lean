import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Minkowski Class-Number Bound Frontier: ℚ(√-3) c₁ vs. ℚ(i) c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let minkImag (d : ℝ) : ℝ := (2 / Real.pi) * Real.sqrt d; minkImag 3 ≤ c1 ∧ minkImag 4 ≤ c2 ∧ ∀ d : ℝ, 3 ≤ d → minkImag 3 ≤ minkImag d

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (220531558168717/200000000000000)
    (1273239544735163/1000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).2
    have hs : Real.sqrt 3 ≤ (173205080756887729354/100000000000000000000:ℝ) :=
      (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
    have hp := Real.pi_gt_d20.le
    linarith only [hs,hp]
  · dsimp only
    rw [show Real.sqrt 4 = 2 by
          rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)], div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).2
    linarith only [Real.pi_gt_d20.le]
  · intro d hd
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd)
      (div_nonneg (by norm_num) Real.pi_pos.le)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
