import Subcubic.Wheel210QuotientBoards
import Subcubic.Wheel210QuotientCutoff
import Subcubic.Wheel210AnalyticSieve

/-! The V=5 analytic sieve applied to the actual prime-divisible board,
with the manuscript square-root cutoff and uniform endpoint conditions. -/
namespace Subcubic.Wheel210
open Oppermann

noncomputable def analyticQuotientDenominator (c L z p : ℝ) : ℝ :=
  Real.log (quotientCutoff L p)+c-
    analyticSubtractionLoss (quotientCutoff L p) z-81/100

theorem quotient_denominator_234_positive {L z p : ℝ}
    (hW : 15 ≤ quotientCutoff L p) (hz : 100000 ≤ z)
    (hWz : quotientCutoff L p < z^2) :
    0 < analyticQuotientDenominator (117/50) L z p :=
  analytic_denominator_234_positive hW hz hWz

theorem quotient_denominator_249_positive {L z p : ℝ}
    (hW : 121 ≤ quotientCutoff L p) (hz : 100000 ≤ z)
    (hWz : quotientCutoff L p < z^2) :
    0 < analyticQuotientDenominator (249/100) L z p :=
  analytic_denominator_249_positive hW hz hWz

theorem odd_interval_quotient_explicit_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z)
    (hp : p.Prime) (hzp : z ≤ (p : ℝ))
    (hW : 15 ≤ quotientCutoff (U-X) p)
    (hWz : quotientCutoff (U-X) p < z^2) :
    ((siftedSet (divisibleSet (oddRealInterval X U) p) z).card : ℝ) <
      ((U-X)/p)/analyticQuotientDenominator (117/50) (U-X) z p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sifted_odd_interval_quotient_card hX hXU (by linarith : 7 < z) hp hzp]
  have h := open_interval_selberg_explicit_234 hgreaves hprime
    (div_nonneg hX hpR.le) ((div_lt_div_iff_of_pos_right hpR).mpr hXU) hW hz hWz
    (by rw [← sub_div]; exact quotientCutoff_sq (sub_nonneg.mpr hXU.le) hpR)
  simpa only [← sub_div, analyticQuotientDenominator] using h

theorem odd_interval_quotient_explicit_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z)
    (hp : p.Prime) (hzp : z ≤ (p : ℝ))
    (hW : 121 ≤ quotientCutoff (U-X) p)
    (hWz : quotientCutoff (U-X) p < z^2) :
    ((siftedSet (divisibleSet (oddRealInterval X U) p) z).card : ℝ) <
      ((U-X)/p)/analyticQuotientDenominator (249/100) (U-X) z p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sifted_odd_interval_quotient_card hX hXU (by linarith : 7 < z) hp hzp]
  have h := open_interval_selberg_explicit_249 hgreaves hprime
    (div_nonneg hX hpR.le) ((div_lt_div_iff_of_pos_right hpR).mpr hXU) hW hz hWz
    (by rw [← sub_div]; exact quotientCutoff_sq (sub_nonneg.mpr hXU.le) hpR)
  simpa only [← sub_div, analyticQuotientDenominator] using h

theorem quotientCutoff_prime_window_domain {L z y c : ℝ} {p : ℕ}
    (hz : 0 < z) (hp : p ∈ primeWindow z y)
    (hlower : c^2*y ≤ (25/162)*L) (hupper : (25/162)*L < z^5) :
    c ≤ quotientCutoff L p ∧ quotientCutoff L p < z^2 := by
  obtain ⟨hpp, hzp, hpy⟩ := mem_primeWindow.mp hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  exact ⟨quotientCutoff_lower_of_endpoint hpR hpy.le hlower,
    quotientCutoff_lt_square_of_endpoint hz hzp hupper⟩

theorem prime_window_quotient_explicit_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z y : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z)
    (hp : p ∈ primeWindow z y)
    (hlower : 15^2*y ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5) :
    ((siftedSet (divisibleSet (oddRealInterval X U) p) z).card : ℝ) <
      ((U-X)/p)/analyticQuotientDenominator (117/50) (U-X) z p := by
  have hW := quotientCutoff_prime_window_domain (by linarith : 0 < z) hp hlower hupper
  obtain ⟨hpp, hzp, _⟩ := mem_primeWindow.mp hp
  exact odd_interval_quotient_explicit_234 hgreaves hprime hX hXU hz hpp hzp hW.1 hW.2

theorem prime_window_quotient_explicit_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z y : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z)
    (hp : p ∈ primeWindow z y)
    (hlower : 121^2*y ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5) :
    ((siftedSet (divisibleSet (oddRealInterval X U) p) z).card : ℝ) <
      ((U-X)/p)/analyticQuotientDenominator (249/100) (U-X) z p := by
  have hW := quotientCutoff_prime_window_domain (by linarith : 0 < z) hp hlower hupper
  obtain ⟨hpp, hzp, _⟩ := mem_primeWindow.mp hp
  exact odd_interval_quotient_explicit_249 hgreaves hprime hX hXU hz hpp hzp hW.1 hW.2

end Subcubic.Wheel210
