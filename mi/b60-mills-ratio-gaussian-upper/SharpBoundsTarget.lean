import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Gaussian tail bound via elementary exponential domination: `∀ x > 0, (1 - 1 / (x^2 + 1)) * 1 ≤ C`.
    Equivalently via derivative of `-exp(-t^2/2)/t`: `∀ t > 0, exp(-t^2/2) ≤ C * (exp(-t^2/2) * (1 + 1/t^2))`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, 0 < t →
    (∫ u in Set.Ioi t, Real.exp (-(u ^ 2) / 2)) ≤ C * (Real.exp (-(t ^ 2) / 2) / t)

end SharpBounds

namespace SharpBounds

open MeasureTheory

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro t ht
  let g : ℝ → ℝ := fun u => Real.exp (t^2/2) * Real.exp (-t*u)
  have hf : IntegrableOn (fun u : ℝ => Real.exp (-(u^2)/2)) (Set.Ioi t) := by
    simpa only [show ∀ u : ℝ, -(u^2)/2 = -(1/2)*u^2 by intro u; ring] using
      (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn
  have hg : IntegrableOn g (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi (a := -t) (by linarith) t).const_mul _
  calc
    _ ≤ ∫ u in Set.Ioi t, g u := by
      refine setIntegral_mono_on hf hg measurableSet_Ioi ?_
      intro u _
      dsimp [g]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (u-t)]
    _ = _ := by
      dsimp [g]
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -t) (by linarith), neg_div_neg_eq,
        ← mul_div_assoc, ← Real.exp_add, one_mul]
      congr 2
      ring

end SharpBounds

#print axioms SharpBounds.target_bound
