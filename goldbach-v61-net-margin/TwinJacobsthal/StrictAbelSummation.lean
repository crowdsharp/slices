import TwinJacobsthal.StrictSummatoryBridge
import Mathlib.NumberTheory.AbelSummation

open scoped BigOperators
open ArithmeticFunction MeasureTheory Filter Set
namespace TwinJacobsthal
noncomputable section

theorem measurable_contourSum (f : ArithmeticFunction ℝ) : Measurable (contourSum f) := by
  change Measurable (fun x => contourSum f x)
  simp_rw [contourSum_eq_sum_range]
  exact (measurable_of_countable (f:=fun N : ℕ => ∑ n∈Finset.range N,f n)).comp Nat.measurable_ceil

theorem inclusiveSum_ae_eq_contour (f : ArithmeticFunction ℝ) :
    inclusiveSum f =ᵐ[volume] contourSum f := by
  filter_upwards [(Set.countable_range (fun n : ℕ => (n:ℝ))).ae_not_mem volume] with x hx
  exact inclusiveSum_eq_contour_of_not_nat f (fun n hn => hx ⟨n,hn⟩)

theorem integrableOn_mul_contourSum (f : ArithmeticFunction ℝ) {a b : ℝ} (ha : 0≤a)
    {g : ℝ→ℝ} (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun t => g t*contourSum f t) (Icc a b) := by
  have h := integrableOn_mul_sum_Icc (fun n => f n) (m:=0) ha hg
  apply h.congr
  filter_upwards [ae_restrict_of_ae (inclusiveSum_ae_eq_contour f)] with t ht
  change g t*inclusiveSum f t=g t*contourSum f t
  rw [ht]

/-- Abel summation with the exact strict-cutoff convention of the manuscript. -/
theorem contourSum_abel (f : ArithmeticFunction ℝ) (w : ℝ→ℝ) {x : ℝ} (hx : 0≤x)
    (hw : ∀ t∈Icc 1 x,DifferentiableAt ℝ w t)
    (hi : IntegrableOn (deriv w) (Icc 1 x)) :
    contourSum (arithmeticTwist (fun n => w n) f) x=
      w x*contourSum f x-∫ t in Ioc 1 x,deriv w t*contourSum f t := by
  have h : inclusiveSum (arithmeticTwist (fun n => w n) f) x=
      w x*inclusiveSum f x-∫ t in Ioc 1 x,deriv w t*inclusiveSum f t := by
    simpa only [inclusiveSum,arithmeticTwist_apply] using
      sum_mul_eq_sub_integral_mul₀ (fun n => f n) (by simp) x hw hi
  have he : (∫ t in Ioc 1 x,deriv w t*inclusiveSum f t)=
      ∫ t in Ioc 1 x,deriv w t*contourSum f t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (inclusiveSum_ae_eq_contour f)] with t ht
    rw [ht]
  rw [he] at h
  have hb := inclusive_weight_difference f w hx
  linarith

theorem inverse_deriv_on_positive {t : ℝ} (ht : 0<t) :
    deriv (fun u : ℝ => u⁻¹) t= -(t^2)⁻¹ := by
  simpa only [one_div] using (hasDerivAt_inv ht.ne').deriv

theorem integrableOn_inverse_square {a b : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))

/-- Reciprocal partial summation, valid at integer and noninteger cutoffs alike. -/
theorem contourSum_reciprocal_abel (f : ArithmeticFunction ℝ) {x : ℝ} (hx : 1≤x) :
    contourSum (arithmeticTwist reciprocalWeight f) x=
      contourSum f x/x+∫ t in Ioc 1 x,contourSum f t/t^2 := by
  have hd : ∀ t∈Icc (1:ℝ) x,DifferentiableAt ℝ (fun u : ℝ => u⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (show t≠0 by linarith [ht.1])).differentiableAt
  have hi : IntegrableOn (deriv (fun u : ℝ => u⁻¹)) (Icc 1 x) := by
    apply (integrableOn_inverse_square (b:=x) (by norm_num : (0:ℝ)<1)).neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (inverse_deriv_on_positive (t:=t) (by linarith [ht.1])).symm
  have h := contourSum_abel f (fun u => u⁻¹) (by linarith : 0≤x) hd hi
  have he : (∫ t in Ioc 1 x,deriv (fun u : ℝ => u⁻¹) t*contourSum f t)=
      -(∫ t in Ioc 1 x,contourSum f t/t^2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [inverse_deriv_on_positive (t:=t) (by linarith [ht.1])]
    ring
  rw [he] at h
  simpa only [reciprocalWeight,div_eq_mul_inv,mul_comm,sub_neg_eq_add] using h

theorem T6_abel {x : ℝ} (hx : 1≤x) :
    T6 x=D6 x/x+∫ t in Ioc 1 x,D6 t/t^2 := by
  have h := contourSum_reciprocal_abel d6Arithmetic hx
  rw [reciprocalTwist_d6] at h
  exact h

end
end TwinJacobsthal
