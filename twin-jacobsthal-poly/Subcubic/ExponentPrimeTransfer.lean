import Subcubic.WeightedPrimeBlocks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! C1 exponent weights: the exact logarithmic substitution and the
prime-sum transfer, with the lower-endpoint error retained. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem logRatio_hasDerivAt {X t : ℝ} (ht : 0 < t) :
    HasDerivAt (logRatio X) (t⁻¹/Real.log X) t :=
  (Real.hasDerivAt_log ht.ne').div_const (Real.log X)

theorem logRatio_continuousOn_power {X a b : ℝ} (hX : 0 < X) :
    ContinuousOn (logRatio X) (Icc (X^a) (X^b)) := by
  intro t ht
  exact (logRatio_hasDerivAt ((Real.rpow_pos_of_pos hX a).trans_le ht.1)).continuousAt.continuousWithinAt

theorem logRatio_derivative_continuousOn_power {X a b : ℝ} (hX : 0 < X) :
    ContinuousOn (fun t : ℝ => t⁻¹/Real.log X) (Icc (X^a) (X^b)) :=
  (continuousOn_id.inv₀ (fun t ht => ((Real.rpow_pos_of_pos hX a).trans_le ht.1).ne')).div_const _

theorem exponent_weight_integral {X a b : ℝ} {W : ℝ → ℝ}
    (hX : 1 < X) (ha : 0 < a) (hab : a ≤ b) (hW : ContinuousOn W (Icc a b)) :
    (∫ t in (X^a)..(X^b), W (logRatio X t)/(t*Real.log t)) =
      ∫ u in a..b, W u/u := by
  have hx : 0 < X := by linarith
  have he := Real.rpow_le_rpow_of_exponent_le hX.le hab
  have hd : ∀ t ∈ uIcc (X^a) (X^b), HasDerivAt (logRatio X) (t⁻¹/Real.log X) t := by
    rw [uIcc_of_le he]
    exact fun t ht => logRatio_hasDerivAt ((Real.rpow_pos_of_pos hx a).trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => t⁻¹/Real.log X) (uIcc (X^a) (X^b)) := by
    rw [uIcc_of_le he]
    exact logRatio_derivative_continuousOn_power hx
  have hg : ContinuousOn (fun u => W u/u) ((logRatio X) '' uIcc (X^a) (X^b)) := by
    apply (hW.div continuousOn_id (fun u hu => (ha.trans_le hu.1).ne')).mono
    rintro u ⟨t,ht,rfl⟩
    rw [uIcc_of_le he] at ht
    exact logRatio_mem_Icc hX ht
  have h := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  rw [logRatio_rpow hX,logRatio_rpow hX] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le he] at ht
  have ht0 := (Real.rpow_pos_of_pos hx a).trans_le ht.1
  have hlog : 0 < Real.log t := Real.log_pos ((Real.one_lt_rpow hX ha).trans_le ht.1)
  dsimp [Function.comp,logRatio]
  field_simp [ht0.ne',hlog.ne',(Real.log_pos hX).ne']
  ring

theorem exponent_weighted_prime_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X a b : ℝ} {W W' : ℝ → ℝ}
    (hX : 1 < X) (ha : 0 < a) (hab : a < b) (hz : 1000 < X^a)
    (hW : ∀ u ∈ Icc a b, 0 ≤ W u) (hanti : AntitoneOn W (Icc a b))
    (hderiv : ∀ u ∈ Icc a b, HasDerivAt W (W' u) u)
    (hcont : ContinuousOn W' (Icc a b)) :
    (∑ p ∈ primeWindow (X^a) (X^b), W (logRatio X p)/p) ≤
      (∫ u in a..b, W u/u)+5/(a*Real.log X)^3*W a := by
  have hx : 0 < X := by linarith
  have hc := logRatio_continuousOn_power (a := a) (b := b) hx
  have hm : MapsTo (logRatio X) (Icc (X^a) (X^b)) (Icc a b) :=
    fun _ ht => logRatio_mem_Icc hX ht
  have hh := nonnegative_weighted_prime_bound hgreaves hprime hz
    (Real.rpow_lt_rpow_of_exponent_lt hX hab)
    (φ := fun t => W (logRatio X t))
    (φ' := fun t => W' (logRatio X t)*(t⁻¹/Real.log X))
    (fun t ht => hW _ (hm ht))
    (fun t ht u hu htu => hanti (hm ht) (hm hu)
      ((strictMonoOn_logRatio hX).monotoneOn
        ((Real.rpow_pos_of_pos hx a).trans_le ht.1)
        ((Real.rpow_pos_of_pos hx a).trans_le hu.1) htu))
    (fun t ht => (hderiv _ (hm ht)).comp t
      (logRatio_hasDerivAt ((Real.rpow_pos_of_pos hx a).trans_le ht.1)))
    ((hcont.comp hc hm).mul (logRatio_derivative_continuousOn_power hx))
  have hcw : ContinuousOn W (Icc a b) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  rw [exponent_weight_integral hX ha hab.le hcw] at hh
  simpa only [logRatio_rpow hX,Real.log_rpow hx] using hh

end Subcubic
