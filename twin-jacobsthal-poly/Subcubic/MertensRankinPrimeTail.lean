import Subcubic.MertensIncreasingPrimeSums
import Subcubic.RankinPrimeTail
import Subcubic.RankinEndpointLogs

/-! The fixed-cutoff Rankin tail retains its original numerical envelope. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem mertens_rankin_fixed_error_le :
    (7/25000 : ℝ) ≤ 5/(Real.log 100000)^3 := by
  have hp : 0 < Real.log (100000 : ℝ) := Real.log_pos (by norm_num)
  have hu : Real.log (100000 : ℝ) ≤ 12 := by linarith [rankin_log_cutoff_bounds.2]
  have hc := pow_le_pow_left₀ hp.le hu 3
  apply (le_div_iff₀ (pow_pos hp 3)).mpr
  nlinarith only [hc]

theorem mertens_rankin_prime_tail_constant {ε : ℝ} (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ))) ≤
      (∫ t in (100000 : ℝ)..z, t^(1/5 : ℝ)/(t*Real.log t)) +
        ε*z^(1/5 : ℝ) := by
  have h := mertens_increasing_weighted_prime_bound hmertens hε (le_refl (100000 : ℝ)) (by norm_num : (3 : ℝ)≤100000)
    hz prime_ne_rankin_cutoff
    (fun t ht => fifthRoot_hasDerivAt (by linarith [ht.1]))
    (continuousOn_fifthRoot_deriv (by norm_num : (0 : ℝ)<100000))
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _)
    (fun t ht => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.1]) _))
  have he : (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(1/5 : ℝ)/p) =
      ∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact fifthRoot_div_eq_neg_four_fifths (by
      have hh := mem_primeWindow.mp hp
      exact_mod_cast hh.1.pos)
  rw [he] at h
  exact h

theorem mertens_rankin_prime_tail_bound (hmertens : PartialMertensInput 100000 (7/25000))
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ))) ≤
      (∫ t in (100000 : ℝ)..z, t^(1/5 : ℝ)/(t*Real.log t)) +
        5*z^(1/5 : ℝ)/(Real.log 100000)^3 := by
  have h := mertens_rankin_prime_tail_constant hmertens (by norm_num) hz
  have he := mul_le_mul_of_nonneg_right mertens_rankin_fixed_error_le
    (Real.rpow_nonneg (by linarith : 0 ≤ z) (1/5 : ℝ))
  apply h.trans
  apply add_le_add_left
  convert he using 1 <;> ring

theorem mertens_rankin_prime_tail_bound_log (hmertens : PartialMertensInput 100000 (7/25000))
    {z : ℝ} (hz : 100000 ≤ z) :
    (∑ p ∈ primeWindow 100000 z, (p : ℝ)^(-(4/5 : ℝ))) ≤
      (∫ v in (Real.log 100000)..Real.log z, Real.exp (v/5)/v) +
        5*z^(1/5 : ℝ)/(Real.log 100000)^3 := by
  simpa only [rankin_log_integral (by norm_num : (1 : ℝ)<100000) hz] using
    mertens_rankin_prime_tail_bound hmertens hz

end Subcubic
