import JacobsthalFormal.SupportAbelIdentityV215

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

theorem support_abel_error_integrable (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hG : ContinuousOn G (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    IntervalIntegrable (fun t => deriv f t*(supportCumulative c t-G t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hE : IntegrableOn (fun t => supportCumulative c t-G t) (Set.Icc a b) :=
    (supportCumulative_integrable c a b).sub hG.integrableOn_Icc
  exact IntegrableOn.continuousOn_mul hdf hE isCompact_Icc

/-- An increasing weight needs a lower error bound throughout the interval
and only an upper error bound at the right endpoint. -/
theorem support_abel_upper_increasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c b-G b ≤ ε) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f b := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const (-δ)) hEi
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (hinc t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left hupper hfb
  have ha' := mul_le_mul_of_nonneg_left (hlower a ⟨le_rfl,hab⟩) hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- A decreasing weight needs an upper error bound throughout the interval
and only a lower error bound at the left endpoint. -/
theorem support_abel_upper_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportCumulative c t-G t ≤ ε)
    (hlower : -δ ≤ supportCumulative c a-G a) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f a := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const ε) hEi
    (fun t ht => mul_le_mul_of_nonpos_left (hupper t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hupper b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hlower hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

end
end JacobsthalFormal
