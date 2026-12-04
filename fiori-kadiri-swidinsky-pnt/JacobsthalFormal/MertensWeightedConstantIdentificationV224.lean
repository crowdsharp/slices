import JacobsthalFormal.MertensWeightedAbelianV224
import JacobsthalFormal.MertensWeightedZetaBoundaryV224
import JacobsthalFormal.MertensHarmonicAnalyticRateV224

/-! Identification of the actual weighted prime-sum limit with the classical
series-defined constant, retaining the proved quantitative error. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- The two independently proved boundary limits identify the unsmoothed constant. -/
theorem mertensWeightedAnalyticConstant_eq_seriesConstant :
    mertensWeightedAnalyticConstant = mertensWeightedConstant :=
  tendsto_nhds_unique mertensWeightedDirichlet_boundary_analyticConstant
    mertensWeightedDirichlet_boundary_seriesConstant_zero

/-- The actual inclusive weighted prime sum has the classical constant term. -/
theorem mertensWeightedRemainder_tendsto_seriesConstant :
    Tendsto mertensWeightedRemainder atTop (𝓝 mertensWeightedConstant) := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedRemainder_tendsto_analyticConstant

/-- Exact tail identity centered at the series-defined classical constant. -/
theorem mertensWeightedRemainder_series_tail_identity {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    mertensWeightedRemainder a-mertensWeightedConstant =
      (primeThetaSummatory a/a-1)-∫ t in Ioi a, primeThetaWeightedError t := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedRemainder_analytic_tail_identity ha

/-- An unconditional quantitative bound at the identified classical constant.
The coefficient is still the coarse explicit one from Pass128. -/
theorem mertensWeightedRemainder_series_error_bound {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a-mertensWeightedConstant| ≤
      6*primeThetaLogDecayConstant/(Real.log a)^2 := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedRemainder_analytic_log_sq_bound ha

end
end JacobsthalFormal
