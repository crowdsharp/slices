import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Montgomery–Dyson GUE Pair-Correlation Density 1 − (sin(π/4) / (π/4))² = 1 − 8/π² ≤ C at u = 1/4 (`1 - (sin(pi / 4) / (pi / 4))^2 = 1 - 8 / pi^2 <= C  (0.18943053...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u ∧ u ≤ 1 / 4 → 1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (189430530862/1000000000000) := by
  intro u ⟨hu,hmax⟩
  have hp := mul_pos Real.pi_pos hu
  have hch := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show Real.pi/4 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩)
      (show 0 ≤ 1 - 4*u by linarith) (show 0 ≤ 4*u by positivity) (by ring : 1-4*u+4*u=1)
  simp only [smul_eq_mul, mul_zero, zero_add,Real.sin_zero,Real.sin_pi_div_four] at hch
  rw [show 4*u*(Real.pi/4)=Real.pi*u by ring] at hch
  have hs : 2*Real.sqrt 2*u ≤ Real.sin (Real.pi*u) := by linarith only [hch]
  have hr : (2*Real.sqrt 2)/Real.pi ≤ Real.sin (Real.pi*u)/(Real.pi*u) := by
    rw [le_div_iff₀ hp]
    convert hs using 1
    field_simp [Real.pi_ne_zero]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ (2*Real.sqrt 2)/Real.pi by positivity) hr 2
  rw [div_pow] at hsquare
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have hnum : 1-(189430530862/1000000000000:ℝ) ≤ (2*Real.sqrt 2)^2/Real.pi^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith only [hπ,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  linarith only [hsquare,hnum]
end SharpBounds

#print axioms SharpBounds.target_bound
