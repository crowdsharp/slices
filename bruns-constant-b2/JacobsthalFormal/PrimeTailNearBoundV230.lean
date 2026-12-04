import JacobsthalFormal.PrimeTailInfiniteAbelV230
import Mathlib.Analysis.Calculus.MeanValue

/-! An unconditional bound for the near part of the weighted prime tail.
The count estimate uses an integer starting point, so neither oddness nor a
Brun--Titchmarsh estimate is required on this part. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

def weightedPrimeTailLogMajorant (t : ℝ) : ℝ := 2*Real.log t/(t*(t-1)^2)

theorem weightedPrimeTailLogMajorant_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt weightedPrimeTailLogMajorant
      (2*((t-1)-(3*t-1)*Real.log t)/(t^2*(t-1)^3)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  have h := ((Real.hasDerivAt_log ht0).const_mul 2).div
    ((hasDerivAt_id t).mul (((hasDerivAt_id t).sub_const 1).pow 2))
    (mul_ne_zero ht0 (pow_ne_zero 2 ht1))
  convert h using 1
  dsimp [weightedPrimeTailLogMajorant]
  field_simp [ht0, ht1]
  ring

/-- The log majorant is decreasing on the full domain `t > 1`. -/
theorem weightedPrimeTailLogMajorant_strictAntiOn :
    StrictAntiOn weightedPrimeTailLogMajorant (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · exact fun t ht => (weightedPrimeTailLogMajorant_hasDeriv ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht1 : 1 < t := interior_subset ht
    have ht0 : 0 < t := by linarith
    have htm : 0 < t-1 := by linarith
    have hl : 0 < Real.log t := Real.log_pos ht1
    have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht0) ht0.le
    have hi : t*t⁻¹=1 := mul_inv_cancel₀ ht0.ne'
    rw [(weightedPrimeTailLogMajorant_hasDeriv ht1).deriv]
    apply div_neg_of_neg_of_pos
    · nlinarith [mul_pos (show 0 < 2*t-1 by linarith) hl]
    · positivity

theorem weightedPrimeTailKernel_le_logMajorant_at_left {a t : ℝ}
    (ha : 1 < a) (hat : a ≤ t) :
    weightedPrimeTailKernel t ≤ weightedPrimeTailLogMajorant a :=
  (weightedPrimeTailKernel_lt_log_majorant (ha.trans_le hat)).le.trans
    (weightedPrimeTailLogMajorant_strictAntiOn.antitoneOn ha (ha.trans_le hat) hat)

/-- A prime interval starting at an integer contains at most its real length. -/
theorem primeCountingReal_sub_le_sub_nat (m : ℕ) {t : ℝ} (hmt : (m : ℝ) ≤ t) :
    primeCountingReal t-primeCountingReal m ≤ t-m := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg m).trans hmt
  have hmn : m ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr hmt
  have hn : Nat.primeCounting ⌊t⌋₊ ≤ Nat.primeCounting m+(⌊t⌋₊-m) := by
    unfold Nat.primeCounting Nat.primeCounting'
    have he : ⌊t⌋₊+1 = (m+1)+(⌊t⌋₊-m) := by omega
    rw [he, Nat.count_add]
    exact Nat.add_le_add_left (Nat.count_le _) _
  rw [primeCountingReal_eq_natPrimeCounting, primeCountingReal_eq_natPrimeCounting,
    Nat.floor_natCast]
  have hcast : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Nat.primeCounting m+((⌊t⌋₊ : ℝ)-m) := by
    rw [← Nat.cast_sub hmn]
    exact_mod_cast hn
  linarith [Nat.floor_le ht0]

theorem weightedPrimeTailIntegrand_le_near_majorant (m : ℕ) (hm : 1 < (m : ℝ))
    {t : ℝ} (hmt : (m : ℝ) ≤ t) :
    weightedPrimeTailIntegrand m t ≤ (t-m)*weightedPrimeTailLogMajorant m := by
  apply mul_le_mul (primeCountingReal_sub_le_sub_nat m hmt)
    (weightedPrimeTailKernel_le_logMajorant_at_left hm hmt)
    (weightedPrimeTailKernel_pos (hm.trans_le hmt)).le (sub_nonneg.mpr hmt)

theorem primeTail_linear_integral (a b : ℝ) :
    (∫ t in a..b, t-a) = (b-a)^2/2 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t-a)^2/2) (t-a) t := by
    simpa using ((((hasDerivAt_id t).sub_const a).pow 2).div_const 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ht : t ∈ uIcc a b) => hd t)
    ((continuous_id.sub continuous_const).intervalIntegrable a b)
  simpa using h

/-- Every finite near interval has this quadratic upper bound. -/
theorem weightedPrimeTail_near_integral_le (m : ℕ) (hm : 1 < (m : ℝ))
    {b : ℝ} (hmb : (m : ℝ) ≤ b) :
    (∫ t in (m : ℝ)..b, weightedPrimeTailIntegrand m t) ≤
      weightedPrimeTailLogMajorant m*(b-m)^2/2 := by
  have hi : IntervalIntegrable (weightedPrimeTailIntegrand m) volume (m : ℝ) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmb).mpr
      (weightedPrimeTailIntegrand_integrableOn_Icc hm b)
  have hj : IntervalIntegrable (fun t : ℝ => (t-m)*weightedPrimeTailLogMajorant m)
      volume (m : ℝ) b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hmb hi hj
    (fun t ht => weightedPrimeTailIntegrand_le_near_majorant m hm ht.1)
  rw [intervalIntegral.integral_mul_const, primeTail_linear_integral] at h
  nlinarith

end
end JacobsthalFormal
