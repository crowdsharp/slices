import Goldbach.J0FullWindowTransfer

/-! The four-layer integral candidate reaches the actual normalized sieve
denominator. Prime-distribution and strict finite-depth premises are explicit. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian WindowTensor

def j0IntegralAlternatingFour (z W : ℝ) : ℝ :=
  J0Inclusive W-cofactorIntegral z W 1 J0Inclusive W+
    cofactorIntegral z W 2 J0Inclusive W/2-
    cofactorIntegral z W 3 J0Inclusive W/6+
    cofactorIntegral z W 4 J0Inclusive W/24

def j0IntegralTransferErrorFour (z W : ℝ) : ℝ :=
  jWeightLogError z*(J0Inclusive (W/z)+J0Inclusive (W/z^2)*jWeightLogEnvelope z W+
    J0Inclusive (W/z^3)*(jWeightLogEnvelope z W)^2/2+
    J0Inclusive (W/z^4)*(jWeightLogEnvelope z W)^3/6)

def j0IntegralDiagonalErrorFour (z W : ℝ) : ℝ :=
  (1/2 : ℝ)*(4/((⌈z⌉₊ : ℝ)-3))*j0CofactorCap W z 2+
    (1/4 : ℝ)*(4/((⌈z⌉₊ : ℝ)-3))*(jWeightLogEnvelope z W)^2*j0CofactorCap W z 4

def j0IntegralFourLower (z W : ℝ) : ℝ :=
  j0IntegralAlternatingFour z W-j0IntegralTransferErrorFour z W-j0IntegralDiagonalErrorFour z W

theorem j0IntegralTransferErrorFour_nonneg {z W : ℝ} (hz : 3 < z) (hzW : z ≤ W) :
    0 ≤ j0IntegralTransferErrorFour z W := by
  have he := jWeightLogError_nonneg hz
  have hw := jWeightLogEnvelope_nonneg hz hzW
  have h1 := J0Inclusive_nonneg (W/z)
  have h2 := J0Inclusive_nonneg (W/z^2)
  have h3 := J0Inclusive_nonneg (W/z^3)
  have h4 := J0Inclusive_nonneg (W/z^4)
  unfold j0IntegralTransferErrorFour
  positivity

theorem firstOrder_rough_eq_cofactorSum {z : ℕ} (hz : 5 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    firstOrderJ0Sum (roughPrimes z) W = J0Inclusive W-cofactorSum z W 1 J0Inclusive W := by
  unfold firstOrderJ0Sum
  rw [missingPrimes_rough_eq_window hz hW]
  rfl

theorem j0IntegralFourLower_le_cartesian {z : ℕ} {W C : ℝ}
    (hz : 5 ≤ z) (hzW : (z : ℝ) ≤ W)
    (hRS : ∀ t ∈ Icc (z : ℝ) W,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    j0IntegralFourLower z W ≤ j0CartesianFourLower (roughPrimes z) W z (jWeightLogEnvelope z W) := by
  have hz3 : (3 : ℝ) < z := by exact_mod_cast (show 3 < z by omega)
  have hW : 0 ≤ W := by linarith
  have h1 := (abs_le.mp (J0_full_iterated_error 1 hW hz3 hzW hRS)).2
  have h2 := (abs_le.mp (J0_pair_integral_error hW hz3 hzW hRS)).1
  have h3 := (abs_le.mp (J0_triple_integral_error hW hz3 hzW hRS)).2
  have h4 := (abs_le.mp (J0_quad_integral_error hW hz3 hzW hRS)).1
  simp only [errorBudget,Nat.cast_one,Nat.sub_self,pow_one,pow_zero,one_mul,mul_one] at h1
  unfold j0CartesianFourLower
  rw [firstOrder_rough_eq_cofactorSum hz hW,missingPrimes_rough_eq_window hz hW]
  unfold j0IntegralFourLower j0IntegralAlternatingFour j0IntegralTransferErrorFour j0IntegralDiagonalErrorFour
  nlinarith

theorem j0IntegralFourLower_le_higher {z : ℕ} {W C : ℝ}
    (hz : 5 ≤ z) (hzW : (z : ℝ) ≤ W) (hcut : W < (z : ℝ)^5)
    (hRS : ∀ t ∈ Icc (z : ℝ) W,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    j0IntegralFourLower z W ≤ higherJ0Sum (roughPrimes z) W := by
  have hz3 : (3 : ℝ) < z := by exact_mod_cast (show 3 < z by omega)
  have hW : 0 ≤ W := by linarith
  apply (j0IntegralFourLower_le_cartesian hz hzW hRS).trans
  apply j0CartesianFourLower_le hW (by exact_mod_cast (show 4 ≤ z by omega)) _ hcut
  · rw [missingPrimes_rough_eq_window hz hW]
    exact primeJWindow_mass_le_envelope hz3 hzW hRS
  · intro p hp
    exact_mod_cast ((mem_missing_roughPrimes hW).mp hp).2.2.1

/-- The existing overlap correction is retained after all four integral transfers. -/
theorem normalizedJ_integralFour_lower {z : ℕ} {W C : ℝ}
    (hz : 8 ≤ z) (hzW : (z : ℝ) ≤ W) (hcut : W < (z : ℝ)^5)
    (hRS : ∀ t ∈ Icc (z : ℝ) W,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    LogDP.sieveDensity (roughPrimes z)*j0IntegralFourLower z W-4/((z : ℝ)-7) ≤
      LogDP.normalizedJ (roughPrimes z) W := by
  have hz5 : 5 ≤ z := by omega
  have hz3 : (3 : ℝ) < z := by exact_mod_cast (show 3 < z by omega)
  have hW : 0 ≤ W := by linarith
  have hB : ∀ p ∈ missingPrimes (roughPrimes z) W, z ≤ p :=
    fun p hp => ((mem_missing_roughPrimes hW).mp hp).2.2.1
  have hm : firstMass (missingPrimes (roughPrimes z) W) LogDP.jWeight ≤ jWeightLogEnvelope z W := by
    rw [missingPrimes_rough_eq_window hz5 hW]
    exact primeJWindow_mass_le_envelope hz3 hzW hRS
  have h := normalizedJ_cartesianFour_lower (roughPrimes_valid z) hW hz hB hcut hm
  have hd : 0 ≤ LogDP.sieveDensity (roughPrimes z) :=
    (LogDP.sieveDensity_pos (fun p hp => by have := (roughPrimes_valid z p hp).2; omega)).le
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (j0IntegralFourLower_le_cartesian hz5 hzW hRS) hd) _).trans h

end ArithmeticSupports
end Goldbach
