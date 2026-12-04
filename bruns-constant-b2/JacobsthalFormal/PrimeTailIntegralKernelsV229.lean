import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact elementary integral identities for the middle and far pieces of the
new O(1/M) tail argument. The prime-count comparison itself is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology
noncomputable section

/-- A primitive of (t-M)/(t-1)^3, with no logarithm. -/
def primeTailRationalPrimitive (M t : ℝ) : ℝ :=
  -1/(t-1)+(M-1)/(2*(t-1)^2)

theorem primeTailRationalPrimitive_hasDeriv {M t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (primeTailRationalPrimitive M) ((t-M)/(t-1)^3) t := by
  have hn : t-1 ≠ 0 := sub_ne_zero.mpr ht
  have hd := ((hasDerivAt_const t (-1 : ℝ)).div ((hasDerivAt_id t).sub_const 1) hn).add
    ((hasDerivAt_const t (M-1)).div
      ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)))
  convert hd using 1
  dsimp [primeTailRationalPrimitive]
  field_simp [hn]
  ring

theorem primeTailRational_integral {M a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t-M)/(t-1)^3) =
      primeTailRationalPrimitive M b-primeTailRationalPrimitive M a := by
  have hc : ContinuousOn (fun t : ℝ => (t-M)/(t-1)^3) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_id.sub continuousOn_const).div
      ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (by linarith [ht.1]))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primeTailRationalPrimitive_hasDeriv (by
      rw [uIcc_of_le hab] at ht; linarith [ht.1])) hc.intervalIntegrable

/-- The primitive tends to zero; no improper-integral convergence is assumed. -/
theorem primeTailRationalPrimitive_tendsto (M : ℝ) :
    Tendsto (primeTailRationalPrimitive M) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hi : Tendsto (fun t : ℝ => 1/(t-1)) atTop (𝓝 0) := ht.const_div_atTop 1
  have h := hi.neg.add ((hi.pow 2).const_mul ((M-1)/2))
  simp only [neg_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  convert h using 1
  ext t
  dsimp [primeTailRationalPrimitive]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end
end JacobsthalFormal
