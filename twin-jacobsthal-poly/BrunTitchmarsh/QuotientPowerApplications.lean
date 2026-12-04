import BrunTitchmarsh.ModerateRangeAssembly
import BrunTitchmarsh.ShiftedOriginBounds
import BrunTitchmarsh.PrimeUnsmoothingAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real-power, quotient, and corrected unsmoothing applications on verified ranges. -/
namespace BrunTitchmarsh

theorem primeCounting_real_power_242 {x θ : ℝ} (hx : 0 < x) (hy : 50 < x^θ)
    (hr : x^θ ≤ 800000000 ∨ 162000000000000 ≤ x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+121/50) := by
  simpa only [Real.log_rpow hx] using primeCounting_242_verified_ranges hx.le hy hr

theorem primeCounting_real_power_twin {x θ : ℝ} (hx : 3 ≤ x) (hy : 1 < x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+twinSharpConstant) := by
  simpa only [Real.log_rpow (show 0<x by linarith)] using primeCounting_shifted3_sharp hx hy

theorem quotient_sifting_242 {x h p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : 50 < h/p)
    (hr : h/p ≤ 800000000 ∨ 162000000000000 ≤ h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+121/50) := by
  convert primeCounting_242_verified_ranges (div_nonneg hx hp.le) hy hr using 1
  ring

theorem quotient_sifting_twin {x h p : ℝ} (hx : 3 ≤ x/p) (hy : 1 < h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+twinSharpConstant) := by
  convert primeCounting_shifted3_sharp hx hy using 1
  ring

theorem primeTriangularSum_242_verified_ranges {x h : ℝ} (hx : 0 ≤ x) (hh : 50 < h)
    (hr : h ≤ 800000000 ∨ 162000000000000 ≤ h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+121/50) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_verified_ranges hx hh hr)

theorem primeHarmonicSum_242_verified_ranges {x h : ℝ} (hx : 0 < x) (hh : 50 < h)
    (hr : h ≤ 800000000 ∨ 162000000000000 ≤ h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+121/50)) :=
  primeHarmonicSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_verified_ranges hx.le hh hr)

theorem primeTriangularSum_twin {x h : ℝ} (hx : 3 ≤ x) (hh : 1 < h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+twinSharpConstant) :=
  primeTriangularSum_lt_of_prime_bound (by linarith) (by linarith) (primeCounting_shifted3_sharp hx hh)

theorem primeHarmonicSum_twin {x h : ℝ} (hx : 3 ≤ x) (hh : 1 < h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+twinSharpConstant)) :=
  primeHarmonicSum_lt_of_prime_bound (by linarith) (by linarith) (primeCounting_shifted3_sharp hx hh)

end BrunTitchmarsh
