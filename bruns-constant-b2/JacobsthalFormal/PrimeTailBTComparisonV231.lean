import JacobsthalFormal.PrimeTailBTInputsV231
import JacobsthalFormal.PrimeTailIntegralKernelsV229

/-! Pointwise and finite-integral majorants for the middle and far pieces of the
weighted prime tail. Every BT-dependent statement retains its exact inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JacobsthalFormal
open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
noncomputable section

theorem weightedPrimeTailKernel_le_cubic {t : ℝ} (ht : 1<t) :
    weightedPrimeTailKernel t ≤ 2*Real.log t/(t-1)^3 := by
  have hm : 0<t-1 := by linarith
  have hl : 0<Real.log t := Real.log_pos ht
  have hd : (t-1)^3 ≤ t*(t-1)^2 := by nlinarith [sq_nonneg (t-1)]
  exact (weightedPrimeTailKernel_lt_log_majorant ht).le.trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.log t) (by positivity) hd)

theorem primeTailRational_intervalIntegrable {M a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => (t-M)/(t-1)^3) volume a b := by
  have hc : ContinuousOn (fun t : ℝ => (t-M)/(t-1)^3) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).div
      ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (by linarith [ht.1]))
  exact hc.intervalIntegrable_of_Icc hab

theorem weightedPrimeTailIntegrand_intervalIntegrable_subinterval {M a b : ℝ}
    (hM : 1<M) (hMa : M≤a) (hab : a≤b) :
    IntervalIntegrable (weightedPrimeTailIntegrand M) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact (weightedPrimeTailIntegrand_integrableOn_Icc hM b).mono_set
    (Icc_subset_Icc hMa le_rfl)

/-- The logarithmic factors cancel on the far interval. -/
theorem weightedPrimeTail_far_pointwise (hLarge : PrimeCountingLargeBT)
    {M t : ℝ} (hM : 55≤M) (ht : 2*M≤t) :
    weightedPrimeTailIntegrand M t ≤ 4*(t-M)/(t-1)^3 := by
  have ht1 : 1<t := by linarith
  have hl : 0<Real.log t := Real.log_pos ht1
  have hy : 0≤t-M := by linarith
  have hh := mul_le_mul (primeCounting_far_log_bound hLarge hM ht).le
    (weightedPrimeTailKernel_le_cubic ht1) (weightedPrimeTailKernel_pos ht1).le
    (div_nonneg (by positivity) hl.le)
  change weightedPrimeTailIntegrand M t ≤ _ at hh
  have he : (2*(t-M)/Real.log t)*(2*Real.log t/(t-1)^3)=4*(t-M)/(t-1)^3 := by
    field_simp [hl.ne',show t-1 ≠ 0 by linarith]
    <;> ring
  exact he ▸ hh

end
end JacobsthalFormal
