import Subcubic.DyadicLogCertificate

/-! Arbitrary-length rational upper and lower logarithm certificates. -/
namespace Subcubic
open scoped BigOperators

def logSeriesLower (N : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, 2*((x-1)/(x+1))^(2*k+1)/(2*k+1:ℕ)

theorem logSeriesLower_bound {x : ℚ} (hx : 1 ≤ x) (N : ℕ) :
    (logSeriesLower N x:ℝ) ≤ Real.log (x:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  let z : ℝ := (x-1)/(x+1)
  have hx1 : (0:ℝ) < x+1 := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hx1.le
  have hz1 : z < 1 := (div_lt_one hx1).mpr (by linarith)
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one
    (show |z| < 1 by rwa [abs_of_nonneg hz0])
  have h := sum_le_tsum (Finset.range N)
    (fun k _ => show 0 ≤ 2*(1/(2*(k:ℝ)+1))*z^(2*k+1) by positivity) hs.summable
  rw [hs.tsum_eq, ← Real.log_div (by positivity : 1+z ≠ 0)
    (ne_of_gt (by linarith : 0 < 1-z))] at h
  have he : (1+z)/(1-z) = (x:ℝ) := by dsimp [z]; field_simp; ring
  rw [he] at h
  convert h using 1
  unfold logSeriesLower
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [z]
  ring

def dyadicLogUpperN (k N : ℕ) (x : ℚ) : ℚ :=
  let z := 1-(2:ℚ)^k/x
  k*(69314718057/10^11)+
    (∑ i ∈ Finset.range N, z^(i+1)/(i+1:ℕ))+z^(N+1)/(1-z)

theorem dyadicLogUpperN_bound {x : ℚ} (hx : 0 < x) (k N : ℕ)
    (hk : (2:ℚ)^k ≤ x) :
    Real.log (x:ℝ) ≤ (dyadicLogUpperN k N x:ℝ) := by
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have hkR : (2:ℝ)^k ≤ x := by exact_mod_cast hk
  let z : ℝ := 1-(2:ℝ)^k/x
  have hz0 : 0 ≤ z := by
    dsimp [z]; exact sub_nonneg.mpr ((div_le_one hxR).mpr hkR)
  have hz1 : z < 1 := by
    dsimp [z]; linarith [div_pos (show (0:ℝ) < 2^k by positivity) hxR]
  have hh := Real.abs_log_sub_add_sum_range_le
    (show |z| < 1 by rwa [abs_of_nonneg hz0]) N
  rw [abs_of_nonneg hz0] at hh
  have he : 1-z = (2:ℝ)^k/x := by dsimp [z]; ring
  have hl : Real.log (1-z) = (k:ℝ)*Real.log 2-Real.log (x:ℝ) := by
    rw [he, Real.log_div (by positivity) hxR.ne', Real.log_pow]
  rw [hl] at hh
  have hsum := (abs_le.mp hh).1
  have htwo := mul_le_mul_of_nonneg_left Oppermann.Window2.log_two_bounds.2.le
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  dsimp [dyadicLogUpperN]
  push_cast
  dsimp [z] at hsum
  norm_num only [Nat.cast_add, Nat.cast_one] at hsum
  linarith

end Subcubic
