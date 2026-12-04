import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportCumulative (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem supportCumulative_measurable (c : ℕ → ℝ) : Measurable (supportCumulative c) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k)).comp Nat.measurable_floor

theorem supportCumulative_integrable (c : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (supportCumulative c) (Set.Icc a b) := by
  apply Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, ‖c k‖)
    (measure_Icc_lt_top.ne) (supportCumulative_measurable c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor ht.2)) (fun _ _ _ => norm_nonneg _)

/-- Exact Abel error identity for any cumulative sequence and C1 comparison
primitive. No analytic estimate on that sequence is assumed here. -/
theorem support_abel_error_identity (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k =
      (∫ t in a..b, f t*deriv G t) + f b*(supportCumulative c b-G b) -
      f a*(supportCumulative c a-G a) -
      ∫ t in a..b, deriv f t*(supportCumulative c t-G t) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdf.integrableOn_Icc)
  have hdGi : IntervalIntegrable (deriv G) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdG.integrableOn_Icc)
  have hdfA : IntervalIntegrable (fun t => deriv f t*supportCumulative c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (supportCumulative_integrable c a b).continuousOn_mul hdf isCompact_Icc
  have hdfG : IntervalIntegrable (fun t => deriv f t*G t) volume a b :=
    hdfi.mul_continuousOn (by simpa only [Set.uIcc_of_le hab] using hGc)
  have hfGp : IntervalIntegrable (fun t => f t*deriv G t) volume a b :=
    hdGi.continuousOn_mul (by simpa only [Set.uIcc_of_le hab] using hfc)
  have habelf := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← integral_of_le hab] at habelf
  have hparts := integral_deriv_mul_eq_sub
    (fun t ht => (hf t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    (fun t ht => (hG t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    hdfi hdGi
  rw [integral_add hdfG hfGp] at hparts
  simp_rw [mul_sub]
  rw [integral_sub hdfA hdfG]
  change _ = _ at habelf
  dsimp only [supportCumulative] at *
  linarith

end
end JacobsthalFormal
