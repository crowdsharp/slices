import Subcubic.RiemannBounds

/-! A two-term positive-series logarithm minorant, suitable for exact
rational quadrature certificates. -/
namespace Subcubic
open scoped BigOperators

theorem log_two_term_lower {x : ℝ} (hx : 1 ≤ x) :
    2*((x-1)/(x+1)+((x-1)/(x+1))^3/3) ≤ Real.log x := by
  let z := (x-1)/(x+1)
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x+1 := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hx1.le
  have hz1 : z < 1 := (div_lt_one hx1).mpr (by linarith)
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one
    (show |z| < 1 by rwa [abs_of_nonneg hz0])
  have h := sum_le_tsum (Finset.range 2)
    (fun k _ => show 0 ≤ 2*(1/(2*(k:ℝ)+1))*z^(2*k+1) by positivity) hs.summable
  rw [hs.tsum_eq] at h
  have hp : 0 < 1+z := by linarith
  have hm : 0 < 1-z := by linarith
  rw [← Real.log_div hp.ne' hm.ne'] at h
  have he : (1+z)/(1-z)=x := by
    dsimp [z]
    field_simp
    <;> ring
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  dsimp [z] at h
  nlinarith only [h]

end Subcubic
