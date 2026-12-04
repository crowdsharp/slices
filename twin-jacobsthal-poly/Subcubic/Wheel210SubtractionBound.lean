import Subcubic.Wheel210LogPrimeSum
import Subcubic.Wheel210ReciprocalCorrection
import Subcubic.Wheel210DenominatorUpper

/-! The manuscript's analytic one-large-prime subtraction estimate, V=5. -/
namespace Subcubic.Wheel210
open Oppermann
open scoped BigOperators

noncomputable def subtractionBudget (W z V : ℝ) : ℝ :=
  (10333/10000)*(logarithmicPrimeBound W z V+subtractionWeight W z/99999)

noncomputable def normalizedSubtractionBudget (L u V : ℝ) : ℝ :=
  (10333/10000)*((u*Real.log u-u+1)*L+(35/8)*Real.log u+
    ((u-1)*L+35/8)*V/L^3+((u-1)*L+35/8)/99999)

theorem weighted_large_prime_correction {W z : ℝ}
    (hz : 100000 ≤ z) (hzW : z ≤ W) :
    (∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)*(q-1))) ≤
      subtractionWeight W z/99999 := by
  have hW0 : 0 ≤ W := by linarith
  have hweight := subtractionWeight_nonneg (by linarith : 0 < z) hzW
  have hsum : (∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)*(q-1))) ≤
      subtractionWeight W z * ∑ q ∈ largePrimes W z, (1:ℝ)/((q:ℝ)*(q-1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hp,hqz,hqW⟩ := (mem_largePrimes hW0).mp hq
    have hqR : (1:ℝ) < q := by exact_mod_cast hp.one_lt
    have hden : 0 ≤ (q:ℝ)*(q-1) := mul_nonneg (by linarith) (by linarith)
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ hden
    have hlog := Real.log_le_log (by linarith : 0 < z) hqz
    unfold subtractionWeight
    linarith
  have hc := mul_le_mul_of_nonneg_left (large_prime_reciprocal_correction hW0 hz).le hweight
  exact hsum.trans (by simpa only [mul_one_div] using hc)

theorem weighted_large_prime_reciprocal_upper (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ} (hz : 100000 ≤ z) (hzW : z ≤ W) :
    (∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)-1)) ≤
      logarithmicPrimeBound W z 5+subtractionWeight W z/99999 := by
  have he : (∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)-1)) =
      (∑ q ∈ largePrimes W z, subtractionWeight W q/q) +
        ∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)*(q-1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hp := ((mem_largePrimes (by linarith : 0 ≤ W)).mp hq).1
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq1 : (q:ℝ)-1 ≠ 0 := by
      have h : (1:ℝ) < q := by exact_mod_cast hp.one_lt
      linarith
    field_simp
    <;> ring
  rw [he]
  exact add_le_add (logarithmic_prime_sum_closed hgreaves hprime (by linarith) hzW)
    (weighted_large_prime_correction hz hzW)

theorem large_prime_subtraction_upper (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ} (hz : 100000 ≤ z) (hzW : z ≤ W) :
    (35/8:ℝ)*(∑ q ∈ largePrimes W z, ((q:ℝ)-1)⁻¹ * fullSelbergDenominator (W/q)) ≤
      subtractionBudget W z 5 := by
  have hW0 : 0 < W := by linarith
  calc
    _ ≤ (10333/10000:ℝ)*∑ q ∈ largePrimes W z, subtractionWeight W q/((q:ℝ)-1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp,_,hqW⟩ := (mem_largePrimes hW0.le).mp hq
      have hqR : (0:ℝ) < q := by exact_mod_cast hp.pos
      have hq1 : (0:ℝ) < (q:ℝ)-1 := by
        have h : (1:ℝ) < q := by exact_mod_cast hp.one_lt
        linarith
      have hj := fullSelbergDenominator_upper ((one_le_div hqR).mpr hqW)
      rw [Real.log_div hW0.ne' hqR.ne'] at hj
      have hm := mul_le_mul_of_nonneg_left hj (mul_nonneg (by norm_num : (0:ℝ) ≤ 35/8) (inv_nonneg.mpr hq1.le))
      convert hm using 1
      · ring
      · unfold subtractionWeight
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_large_prime_reciprocal_upper hgreaves hprime hz hzW) (by norm_num)

theorem subtractionBudget_eq_normalized {W z : ℝ} (hz : 1 < z) (hzW : z ≤ W) (V : ℝ) :
    subtractionBudget W z V = normalizedSubtractionBudget (Real.log z) (Real.log W/Real.log z) V := by
  have hLz := (Real.log_pos hz).ne'
  have hLW := (Real.log_pos (hz.trans_le hzW)).ne'
  have he : Real.log (Real.log W/Real.log z) = Real.log (Real.log W)-Real.log (Real.log z) :=
    Real.log_div hLW hLz
  unfold subtractionBudget logarithmicPrimeBound normalizedSubtractionBudget subtractionWeight
  rw [he]
  field_simp
  <;> ring

theorem large_prime_subtraction_normalized (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ} (hz : 100000 ≤ z) (hzW : z ≤ W) :
    (35/8:ℝ)*(∑ q ∈ largePrimes W z, ((q:ℝ)-1)⁻¹ * fullSelbergDenominator (W/q)) ≤
      normalizedSubtractionBudget (Real.log z) (Real.log W/Real.log z) 5 := by
  rw [← subtractionBudget_eq_normalized (by linarith : 1 < z) hzW]
  exact large_prime_subtraction_upper hgreaves hprime hz hzW

end Subcubic.Wheel210
