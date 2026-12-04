import Goldbach.RankinMass20k
import Goldbach.RankinCutoffUniform

/-! Revision 4's exact real-valued Rankin construction at cutoff 20,000.
The finite mass and series remainders are discharged. The analytic prime-tail
comparison and outward numerical endpoints remain explicit hypotheses. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries
namespace Revision4

def upperConstant (α zeff E : ℝ) : ℝ :=
  2*ein α+Cutoff.correction 20000 ((α/Real.log zeff)*Real.log 20000)+E

def alpha (i : ℕ) : ℝ := ((6+2*i : ℕ) : ℝ)/10

theorem finite_correction {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 4) :
    weightedExp (Cutoff.primes 20000) smallWeight (Cutoff.ratio 20000) x-2*ein x ≤
      Cutoff.correction 20000 X :=
  Cutoff.prime_correction (by norm_num) prime_mass_20k hx hxX hX

/-- Unlike the generic theorem, no finite mass premise remains. -/
theorem log_bound {P : Finset ℕ} (hS : Cutoff.primes 20000 ⊆ P)
    {α zeff z E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(ein α-ein ((α/Real.log z)*Real.log 20000))+E) :
    LogDP.rankinLog P (α/Real.log z) ≤ upperConstant α zeff E := by
  have hr := Cutoff.scaled_range (p0 := 20000) (by norm_num) hα hα4 heff hz
  exact Cutoff.uniform_log_bound (by norm_num) prime_mass_20k hS hr.1 hr.2.1 hr.2.2 htail

theorem log_bound_of_integral_tail {P : Finset ℕ} (hS : Cutoff.primes 20000 ⊆ P)
    {α zeff z E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E) :
    LogDP.rankinLog P (α/Real.log z) ≤ upperConstant α zeff E := by
  rw [scaled_prime_tail_integral (by norm_num) (heff.trans hz) hα] at htail
  exact log_bound hS hα hα4 heff hz htail

theorem candidate_of_integral_tail {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W E : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E) :
    1-Real.exp (upperConstant α zeff E-α*u) ≤ LogDP.normalizedJ P W :=
  LogDP.rankin_kernel_candidate hP (by linarith) hα hW
    (log_bound_of_integral_tail hS hα hα4 heff hz htail)

/-- If the Stieltjes estimate is supplied for the undoubled prime moment,
the constant needs twice that error. This does not evaluate the analytic error. -/
theorem log_bound_of_prime_moment {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z e : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hmoment : (∑ p ∈ P \ Cutoff.primes 20000,
        ((p : ℝ)^(α/Real.log z)-1)/(p : ℝ)) ≤
      (∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+e) :
    LogDP.rankinLog P (α/Real.log z) ≤ upperConstant α zeff (2*e) :=
  log_bound_of_integral_tail hS hα hα4 heff hz (Cutoff.log_tail_of_prime_moment hP hmoment)

/-- Exact integer subtraction in the lower certificate, conditional on the
exponent and exponential endpoints returned by the numerical evaluator. -/
theorem rounded_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W E T : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E)
    (hT : upperConstant α zeff E-α*u ≤ T)
    {s H : ℤ} (hs : 0 < s) (hH : Real.exp T ≤ (H : ℝ)/(s : ℝ)) :
    ((s-H : ℤ) : ℝ)/(s : ℝ) ≤ LogDP.normalizedJ P W :=
  LogDP.rounded_rankin_candidate hP (by linarith) hα hW
    (log_bound_of_integral_tail hS hα hα4 heff hz htail) hT hs hH

theorem rounded_inverse {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W E T : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E)
    (hT : upperConstant α zeff E-α*u ≤ T)
    {s H : ℤ} (hs : 0 < s) (hH : Real.exp T ≤ (H : ℝ)/(s : ℝ)) (hmargin : H < s) :
    0 < LogDP.normalizedJ P W ∧
      1/LogDP.normalizedJ P W ≤ (s : ℝ)/((s-H : ℤ) : ℝ) :=
  LogDP.rounded_rankin_inverse hP (by linarith) hα hW
    (log_bound_of_integral_tail hS hα hα4 heff hz htail) hT hs hH hmargin

theorem divisor_candidate {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, 3 ≤ p) (hS : Cutoff.primes 20000 ⊆ P)
    {α zeff z u W E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 20000 ≤ zeff) (hz : zeff ≤ z) (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (α/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E) :
    1-Real.exp (upperConstant α zeff E-α*u) ≤
      LogDP.sieveDensity P * ArithmeticSupports.J P W := by
  have hc := candidate_of_integral_tail hP hS hα hα4 heff hz hW htail
  simpa only [LogDP.normalizedJ, ArithmeticSupports.supportSum_eq_divisorSum hprime,
    ArithmeticSupports.J] using hc

/-- Every one of revision 4's sixteen sampled parameters uses this construction. -/
theorem grid_log_bound {i : ℕ} (hi : i < 16)
    {P : Finset ℕ} (hS : Cutoff.primes 20000 ⊆ P) {zeff z E : ℝ}
    (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (htail : LogDP.rankinLog (P \ Cutoff.primes 20000) (alpha i/Real.log z) ≤
      2*(∫ t in (20000 : ℝ)..z, (t^(alpha i/Real.log z)-1)/(t*Real.log t))+E) :
    LogDP.rankinLog P (alpha i/Real.log z) ≤ upperConstant (alpha i) zeff E :=
  log_bound_of_integral_tail hS (revision4_alpha_range hi).1 (revision4_alpha_range hi).2
    heff hz htail

end Revision4
end RankinSeries
end Goldbach
