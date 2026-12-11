import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Peak GUE Pair-Correlation Density sup_{0 < u ≤ 1/2} (1 − (sin(πu)/(πu))²) ≤ C (`sup_{0 < u <= 1/2} (1 - (sin(pi * u) / (pi * u))^2) <= C  (3/5 = 0.60 -> 1 - 4/pi^2 = 0.59471527...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u ∧ u ≤ (1 : ℝ) / 2 → 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (594715265431/1000000000000) := by
  intro u ⟨hu,hmax⟩
  have hp := mul_pos Real.pi_pos hu
  have harg : Real.pi*u ≤ Real.pi/2 := by nlinarith only [mul_le_mul_of_nonneg_left hmax Real.pi_pos.le]
  have hch := Real.mul_le_sin hp.le harg
  have hs : 2*u ≤ Real.sin (Real.pi*u) := by
    convert hch using 1
    field_simp [Real.pi_ne_zero]
  have hr : 2/Real.pi ≤ Real.sin (Real.pi*u)/(Real.pi*u) := by
    rw [le_div_iff₀ hp]
    convert hs using 1
    field_simp [Real.pi_ne_zero]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ 2/Real.pi by positivity) hr 2
  rw [div_pow] at hsquare
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have hnum : 1-(594715265431/1000000000000:ℝ) ≤ 2^2/Real.pi^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith only [hπ]
  linarith only [hsquare,hnum]
end SharpBounds

#print axioms SharpBounds.target_bound
