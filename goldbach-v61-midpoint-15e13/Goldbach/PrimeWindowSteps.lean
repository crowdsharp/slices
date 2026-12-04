import Goldbach.JWeightCartesianTransfer

/-! Inclusive upper step weights and finite nonnegative superpositions.
The lower prime endpoint remains in the discrete window even when an integral
has length zero. No derivative assumption is imposed on the step weights. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

def upperStep (c t : ℝ) : ℝ := if t ≤ c then 1 else 0

theorem upperStep_nonneg (c t : ℝ) : 0 ≤ upperStep c t := by
  unfold upperStep
  split_ifs <;> norm_num

theorem upperStep_mul_integrable {z U : ℝ} (hz : 1 < z) (hzu : z ≤ U) (c : ℝ) :
    IntervalIntegrable (fun t => upperStep c t*jDensity t) volume z U := by
  rw [intervalIntegrable_iff]
  have h := (jDensity_integrable hz hzu).def'.indicator (t := Iic c) measurableSet_Iic
  simpa only [upperStep, Set.indicator, Set.mem_Iic, ite_mul, one_mul, zero_mul] using h

theorem weighted_upperStep {z U c : ℝ} (hz : 0 ≤ z) (hzu : z ≤ U) (hzc : z ≤ c) :
    weightedJWindow z U (upperStep c) = firstMass (primeJWindow z (min U c)) LogDP.jWeight := by
  have he : (primeJWindow z U).filter (fun (p : ℕ) => (p : ℝ) ≤ c) = primeJWindow z (min U c) := by
    ext p
    rw [Finset.mem_filter, mem_primeJWindow (hz.trans hzu),
      mem_primeJWindow (le_min (hz.trans hzu) (hz.trans hzc))]
    simp only [le_min_iff]
    tauto
  rw [← he, firstMass, Finset.sum_filter]
  unfold weightedJWindow upperStep
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

theorem integral_upperStep {z U c : ℝ} (hz : 1 < z) (hzu : z ≤ U) (hzc : z ≤ c) :
    (∫ t in z..U, upperStep c t*jDensity t) = jWindowModel z (min U c) := by
  have he : (∫ t in z..U, upperStep c t*jDensity t) =
      ∫ t in z..U, (Iic (min U c)).indicator jDensity t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htU : t ≤ U := (by simpa only [uIcc_of_le hzu] using ht : t ∈ Icc z U).2
    simp only [upperStep, Set.indicator, Set.mem_Iic, le_min_iff, htU, true_and,
      ite_mul, one_mul, zero_mul]
  rw [he]
  change (∫ t in z..U, ({x : ℝ | x ≤ min U c}).indicator jDensity t) = _
  rw [intervalIntegral.integral_indicator ⟨le_min hzu hzc,min_le_left _ _⟩]
  exact integral_jWindowDensity hz (le_min hzu hzc)

theorem upperStep_error {z U c ε : ℝ} (hz : 1 < z) (hzu : z ≤ U) (hzc : z ≤ c)
    (herr : ∀ t ∈ Icc z U, |firstMass (primeJWindow z t) LogDP.jWeight-jWindowModel z t| ≤ ε) :
    |weightedJWindow z U (upperStep c)-(∫ t in z..U, upperStep c t*jDensity t)| ≤ ε := by
  rw [weighted_upperStep (by linarith) hzu hzc, integral_upperStep hz hzu hzc]
  exact herr (min U c) ⟨le_min hzu hzc,min_le_left _ _⟩

def stepKernel (S : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ S, a n*upperStep (c n) t

theorem stepKernel_at_left (S : Finset ℕ) (a c : ℕ → ℝ) {z : ℝ}
    (hc : ∀ n ∈ S, z ≤ c n) : stepKernel S a c z = ∑ n ∈ S, a n := by
  unfold stepKernel
  apply Finset.sum_congr rfl
  intro n hn
  simp only [upperStep, if_pos (hc n hn), mul_one]

theorem stepKernel_mul_integrable (S : Finset ℕ) (a c : ℕ → ℝ) {z U : ℝ}
    (hz : 1 < z) (hzu : z ≤ U) :
    IntervalIntegrable (fun t => stepKernel S a c t*jDensity t) volume z U := by
  have h := IntervalIntegrable.sum (s := S)
    (fun n _ => (upperStep_mul_integrable hz hzu (c n)).const_mul (a n))
  convert h using 1
  ext t
  simp only [stepKernel, Finset.sum_mul, mul_assoc, Finset.sum_apply]

theorem weighted_stepKernel (S : Finset ℕ) (a c : ℕ → ℝ) (z U : ℝ) :
    weightedJWindow z U (stepKernel S a c) =
      ∑ n ∈ S, a n*weightedJWindow z U (upperStep (c n)) := by
  unfold weightedJWindow stepKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem integral_stepKernel (S : Finset ℕ) (a c : ℕ → ℝ) {z U : ℝ}
    (hz : 1 < z) (hzu : z ≤ U) :
    (∫ t in z..U, stepKernel S a c t*jDensity t) =
      ∑ n ∈ S, a n*(∫ t in z..U, upperStep (c n) t*jDensity t) := by
  simp only [stepKernel, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum
    (fun n _ => (upperStep_mul_integrable hz hzu (c n)).const_mul (a n))]
  simp only [intervalIntegral.integral_const_mul]

/-- Positive step superpositions cost epsilon times their total active mass. -/
theorem stepKernel_error (S : Finset ℕ) (a c : ℕ → ℝ) {z U ε : ℝ}
    (hz : 1 < z) (hzu : z ≤ U) (ha : ∀ n ∈ S, 0 ≤ a n) (hc : ∀ n ∈ S, z ≤ c n)
    (herr : ∀ t ∈ Icc z U, |firstMass (primeJWindow z t) LogDP.jWeight-jWindowModel z t| ≤ ε) :
    |weightedJWindow z U (stepKernel S a c)-
      (∫ t in z..U, stepKernel S a c t*jDensity t)| ≤ ε*stepKernel S a c z := by
  rw [weighted_stepKernel, integral_stepKernel S a c hz hzu, stepKernel_at_left S a c hc,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ S, |a n*weightedJWindow z U (upperStep (c n))-
        a n*(∫ t in z..U, upperStep (c n) t*jDensity t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, ε*a n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← mul_sub, abs_mul, abs_of_nonneg (ha n hn), mul_comm ε]
      exact mul_le_mul_of_nonneg_left (upperStep_error hz hzu (hc n hn) herr) (ha n hn)

end ArithmeticSupports
end Goldbach
