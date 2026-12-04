import FourierDensity91

namespace TwinBrunSieve.Certificate93Brun

open MeasureTheory

noncomputable def savedDensity (t : ℝ) : ℝ := (83 / 5 / (Real.log t)^3) / t

theorem saved_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, savedDensity t) = (83 / 10) / (Real.log a)^2 - (83 / 10) / (Real.log b)^2 := by
  have hscale : savedDensity = fun t => (83 / 80 : ℝ) * Certificate91.savedDensity t := by
    funext t
    unfold savedDensity Certificate91.savedDensity
    ring
  rw [hscale, intervalIntegral.integral_const_mul, Certificate91.saved_integral ha hab]
  ring

end TwinBrunSieve.Certificate93Brun
