import Subcubic.Wheel210QuotientSieve
import Oppermann.SieveApplication

/-! A finite upper bound for the actual Richert prime-deletion sum.
There is no per-prime rounding term: the quotient correspondence is exact. -/
namespace Subcubic.Wheel210
open Oppermann Finset
open scoped BigOperators

noncomputable def analyticPrimeDeletionBound (c L z y : ℝ) : ℝ :=
  L * ∑ p ∈ primeWindow z y,
    logWeight y p / ((p : ℝ)*analyticQuotientDenominator c L z p)

theorem weighted_counts_le_quotient_sum (T : Finset ℕ) (w D C : ℕ → ℝ) (L : ℝ)
    (hw : ∀ p ∈ T, 0 ≤ w p)
    (hC : ∀ p ∈ T, C p ≤ (L/p)/D p) :
    (∑ p ∈ T, w p*C p) ≤ L*∑ p ∈ T, w p/((p : ℝ)*D p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  calc
    w p*C p ≤ w p*((L/p)/D p) := mul_le_mul_of_nonneg_left (hC p hp) (hw p hp)
    _ = L*(w p/((p : ℝ)*D p)) := by ring

theorem weighted_prime_deletion_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z y : ℝ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z) (hy : 1 < y)
    (hlower : 15^2*y ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5) :
    (∑ p ∈ primeWindow z y, logWeight y p *
      (siftedSet (divisibleSet (oddRealInterval X U) p) z).card) ≤
      analyticPrimeDeletionBound (117/50) (U-X) z y := by
  apply weighted_counts_le_quotient_sum (primeWindow z y) (logWeight y)
    (fun p => analyticQuotientDenominator (117/50) (U-X) z p)
  · exact fun _ hp => logWeight_nonneg hy hp
  · exact fun _ hp => (prime_window_quotient_explicit_234
      hgreaves hprime hX hXU hz hp hlower hupper).le

theorem weighted_prime_deletion_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U z y : ℝ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ z) (hy : 1 < y)
    (hlower : 121^2*y ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5) :
    (∑ p ∈ primeWindow z y, logWeight y p *
      (siftedSet (divisibleSet (oddRealInterval X U) p) z).card) ≤
      analyticPrimeDeletionBound (249/100) (U-X) z y := by
  apply weighted_counts_le_quotient_sum (primeWindow z y) (logWeight y)
    (fun p => analyticQuotientDenominator (249/100) (U-X) z p)
  · exact fun _ hp => logWeight_nonneg hy hp
  · exact fun _ hp => (prime_window_quotient_explicit_249
      hgreaves hprime hX hXU hz hp hlower hupper).le

theorem power_interval_weighted_deletion_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {β x z y : ℝ}
    (hx : 0 ≤ x) (hwidth : x^β < (x+1)^β-1) (hz : 100000 ≤ z) (hy : 1 < y)
    (hlower : 15^2*y ≤ (25/162)*(((x+1)^β-1)-x^β))
    (hupper : (25/162)*(((x+1)^β-1)-x^β) < z^5) :
    (∑ p ∈ primeWindow z y, logWeight y p *
      (siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤
      analyticPrimeDeletionBound (117/50) (((x+1)^β-1)-x^β) z y :=
  weighted_prime_deletion_234 hgreaves hprime (Real.rpow_nonneg hx β) hwidth hz hy hlower hupper

theorem power_interval_weighted_deletion_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {β x z y : ℝ}
    (hx : 0 ≤ x) (hwidth : x^β < (x+1)^β-1) (hz : 100000 ≤ z) (hy : 1 < y)
    (hlower : 121^2*y ≤ (25/162)*(((x+1)^β-1)-x^β))
    (hupper : (25/162)*(((x+1)^β-1)-x^β) < z^5) :
    (∑ p ∈ primeWindow z y, logWeight y p *
      (siftedSet (divisibleSet (powerOddInterval β x) p) z).card) ≤
      analyticPrimeDeletionBound (249/100) (((x+1)^β-1)-x^β) z y :=
  weighted_prime_deletion_249 hgreaves hprime (Real.rpow_nonneg hx β) hwidth hz hy hlower hupper

theorem weightedSiftedSum_quotient_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k₁ k₂ : ℝ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ X^(1/k₁)) (hy : 1 < X^(1/k₂))
    (hlower : 15^2*X^(1/k₂) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < (X^(1/k₁))^5) :
    weightedSiftedSum (oddRealInterval X U) X k₁ k₂ ≤
      analyticPrimeDeletionBound (117/50) (U-X) (X^(1/k₁)) (X^(1/k₂)) :=
  weighted_prime_deletion_234 hgreaves hprime hX hXU hz hy hlower hupper

theorem weightedSiftedSum_quotient_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k₁ k₂ : ℝ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 100000 ≤ X^(1/k₁)) (hy : 1 < X^(1/k₂))
    (hlower : 121^2*X^(1/k₂) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < (X^(1/k₁))^5) :
    weightedSiftedSum (oddRealInterval X U) X k₁ k₂ ≤
      analyticPrimeDeletionBound (249/100) (U-X) (X^(1/k₁)) (X^(1/k₂)) :=
  weighted_prime_deletion_249 hgreaves hprime hX hXU hz hy hlower hupper

end Subcubic.Wheel210
