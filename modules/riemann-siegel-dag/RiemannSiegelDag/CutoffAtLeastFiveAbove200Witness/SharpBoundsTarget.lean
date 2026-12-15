import RiemannSiegelDag.Specs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace RiemannSiegelDag.CutoffAtLeastFiveAbove200Witness

theorem rs_cutoff_ge5_ok : Specs.CutoffAtLeastFiveAbove200WitnessSpec := by
  intro t ht
  have hden : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hquot : 25 < t / (2 * Real.pi) :=
    (lt_div_iff₀ hden).2 (by linarith [Real.pi_lt_four])
  refine ⟨Nat.le_floor ?_, hquot⟩
  change (5 : ℝ) ≤ Real.sqrt (t / (2 * Real.pi))
  calc
    5 = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    _ ≤ _ := Real.sqrt_le_sqrt hquot.le

#print axioms rs_cutoff_ge5_ok

end RiemannSiegelDag.CutoffAtLeastFiveAbove200Witness
