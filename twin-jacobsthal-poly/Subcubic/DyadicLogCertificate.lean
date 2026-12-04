import Subcubic.StatementChecks

/-! A rational logarithm upper certificate with dyadic argument reduction.
Its arithmetic can be checked by kernel reduction at arbitrary rational
endpoints. The analytic error bound is proved once here. -/
namespace Subcubic
open scoped BigOperators

def dyadicLogUpper (k : ℕ) (x : ℚ) : ℚ :=
  let z := 1-(2:ℚ)^k/x
  k*(69314718057/10^11)+
    (∑ i ∈ Finset.range 16, z^(i+1)/(i+1:ℕ))+z^17/(1-z)

theorem dyadicLogUpper_bound {x : ℚ} (hx : 0 < x) (k : ℕ) (hk : (2:ℚ)^k ≤ x) :
    Real.log (x:ℝ) ≤ (dyadicLogUpper k x : ℝ) := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hkR : (2:ℝ)^k ≤ x := by exact_mod_cast hk
  let z : ℝ := 1-(2:ℝ)^k/x
  have hz0 : 0 ≤ z := by
    dsimp [z]; exact sub_nonneg.mpr ((div_le_one hxR).mpr hkR)
  have hz1 : z < 1 := by
    dsimp [z]; linarith [div_pos (show (0:ℝ)<2^k by positivity) hxR]
  have hh := Real.abs_log_sub_add_sum_range_le
    (show |z| < 1 by rwa [abs_of_nonneg hz0]) 16
  rw [abs_of_nonneg hz0] at hh
  have he : 1-z=(2:ℝ)^k/x := by dsimp [z]; ring
  have hl : Real.log (1-z) = (k:ℝ)*Real.log 2-Real.log (x:ℝ) := by
    rw [he, Real.log_div (by positivity) hxR.ne', Real.log_pow]
  rw [hl] at hh
  have hsum := (abs_le.mp hh).1
  have htwo := mul_le_mul_of_nonneg_left Oppermann.Window2.log_two_bounds.2.le
    (Nat.cast_nonneg k : (0:ℝ)≤k)
  dsimp [dyadicLogUpper]
  push_cast
  dsimp [z] at hsum
  norm_num only [Nat.cast_add, Nat.cast_one] at hsum
  linarith

end Subcubic
