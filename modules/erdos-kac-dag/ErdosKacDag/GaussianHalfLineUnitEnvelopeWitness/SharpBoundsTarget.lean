import ErdosKacDag.Specs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ErdosKacDag.GaussianHalfLineUnitEnvelopeWitness


theorem gaussian_cdf_unit_env_ok : ErdosKacDag.Specs.GaussianHalfLineUnitEnvelopeWitnessSpec := by
  intro z
  let f : ℝ → ℝ := fun t => Real.exp (-(1 / 2) * t ^ 2)
  have hf (t : ℝ) : 0 ≤ f t := (Real.exp_pos _).le
  have hs : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)
  have ht : (∫ t : ℝ, f t) = Real.sqrt (2 * Real.pi) := by
    change (∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2)) = _
    rw [integral_gaussian]
    congr 1
    ring
  unfold Specs.stdNormalHalfLineCdf
  simp_rw [show ∀ t : ℝ, Real.exp (-(t ^ 2) / 2) = f t by
    intro t
    unfold f
    congr 1
    ring]
  refine ⟨mul_nonneg (one_div_nonneg.mpr hs.le) (MeasureTheory.integral_nonneg hf), ?_⟩
  calc
    _ ≤ (1 / Real.sqrt (2 * Real.pi)) * (∫ t : ℝ, f t) :=
      mul_le_mul_of_nonneg_left
        (MeasureTheory.setIntegral_le_integral
          (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
          (Filter.Eventually.of_forall hf)) (one_div_nonneg.mpr hs.le)
    _ = 1 := by rw [ht, one_div_mul_cancel hs.ne']

end ErdosKacDag.GaussianHalfLineUnitEnvelopeWitness
