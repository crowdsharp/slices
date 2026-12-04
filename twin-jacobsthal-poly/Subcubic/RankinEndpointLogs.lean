import Subcubic.WindowLogCertificates

/-! Outward logarithm enclosures for the three Rankin-damped manuscript windows. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic
open scoped BigOperators

theorem rankin_log_ten_bounds :
    (23025850929/10^10 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (23025850931/10^10 : ℝ) := by
  have h2 := Oppermann.Window2.log_two_bounds
  have h5 := Oppermann.Window1.log_five_four_bounds
  rw [window_log_ten_identity]
  constructor <;> linarith

theorem rankin_log_cutoff_bounds :
    (575646273/50000000 : ℝ) ≤ Real.log 100000 ∧ Real.log 100000 ≤ (5756463/500000 : ℝ) := by
  have h := rankin_log_ten_bounds
  rw [show (100000 : ℝ) = 10^5 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem rankin_log_cutoff_lower : (575646273/50000000 : ℝ) ≤ Real.log 100000 :=
  rankin_log_cutoff_bounds.1

theorem rankin_log_95_64_bounds :
    (39499380823/10^11 : ℝ) < Real.log (95/64) ∧
      Real.log (95/64) < (39499380825/10^11 : ℝ) := by
  apply Oppermann.log_bounds_from_series 32 <;>
    norm_num [Finset.sum_range_succ] <;>
    (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem rankin_first_log_identity :
    Real.log (95*10^37 : ℝ) = 37*Real.log 10+6*Real.log 2+Real.log (95/64) := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  rw [show (95 : ℝ) = 2^6*(95/64) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num
  ring

theorem rankin_log_endpoint_01_bounds :
    ((11966603/1000000) : ℝ) ≤ Real.log (95*10^37 : ℝ)/(15/2) ∧
      Real.log (95*10^37 : ℝ)/(15/2) ≤ ((2991651/250000) : ℝ) := by
  have h10 := rankin_log_ten_bounds
  have h2 := Oppermann.Window2.log_two_bounds
  have h95 := rankin_log_95_64_bounds
  rw [rankin_first_log_identity]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem rankin_log_endpoint_02_bounds :
    ((2517493/200000) : ℝ) ≤ Real.log (10^41 : ℝ)/(15/2) ∧
      Real.log (10^41 : ℝ)/(15/2) ≤ ((6293733/500000) : ℝ) := by
  have h10 := rankin_log_ten_bounds
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem rankin_log_endpoint_03_bounds :
    ((155273/12500) : ℝ) ≤ Real.log (10^41 : ℝ)/(38/5) ∧
      Real.log (10^41 : ℝ)/(38/5) ≤ ((12421841/1000000) : ℝ) := by
  have h10 := rankin_log_ten_bounds
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem rankin_log_endpoint_04_bounds :
    ((2666151/200000) : ℝ) ≤ Real.log (10^44 : ℝ)/(38/5) ∧
      Real.log (10^44 : ℝ)/(38/5) ≤ ((3332689/250000) : ℝ) := by
  have h10 := rankin_log_ten_bounds
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem rankin_log_endpoint_05_bounds :
    ((2666151/200000) : ℝ) ≤ Real.log (10^44 : ℝ)/(38/5) ∧
      Real.log (10^44 : ℝ)/(38/5) ≤ ((3332689/250000) : ℝ) := by
  exact rankin_log_endpoint_04_bounds

theorem rankin_log_endpoint_06_bounds :
    ((7422807/500000) : ℝ) ≤ Real.log (10^49 : ℝ)/(38/5) ∧
      Real.log (10^49 : ℝ)/(38/5) ≤ ((2969123/200000) : ℝ) := by
  have h10 := rankin_log_ten_bounds
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

end Subcubic
