import FourierOriginCost91
import Pass90FiniteDenominator
import Pass90FiniteCount
import FourierDensity91
import Pass76Counts
import Pass77Abel
import Pass77Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Pass77Series
import Pass77Start
import Pass77Quadrature

namespace TwinBrunSieve.Certificate91
open Certificate76 Certificate90Fourier

/-- The reserve between the two finite Fourier denominators pays for all starts removed by sifting. -/
theorem finite_cutoff_slack {y : ℝ} (hy : 0<y) (hl : 270≤Real.log y) :
    countAtShift (1061/100) y + ((⌊regularQ y⌋₊+1:ℕ):ℝ) < countAtShift (53/5) y := by
  exact origin_cost hy hl Certificate89.manuscript_constant_interval.1.le
    (cutoff_le_two_sqrt (y:=y) (by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]))

/-- The explicit shift 10.60, uniformly in the real origin including zero. -/
theorem finite_fourier_shift_every_origin {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 270≤Real.log y) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/(Real.log y*(Real.log y+53/5)) := by
  change intervalMass x y < countAtShift (53/5) y
  by_contra! h
  have hQ := finite_cutoff_large hy hl
  have hQ3 : 3≤regularQ y := by linarith only [hQ]
  have hl0 : 0<Real.log y := by linarith
  have hC := twinConstant_pos
  have hz : 0 < intervalMass x y := (show 0<countAtShift (53/5) y by unfold countAtShift; positivity).trans_le h
  have heq : intervalMass x y = ((twinPrimeInterval x y).card:ℝ) := by rw [intervalMass,twinPrimeCount_difference hx hy.le]
  have hn : (twinPrimeInterval x y).Nonempty := Finset.card_pos.mp (by rw [heq] at hz; exact_mod_cast hz)
  have hs := finite_sifted_bound hy hQ3 hn (finite_loss_bound hx hy hl h)
    (show 0<Real.log y*(Real.log y+1061/100) by positivity) (finite_denominator hy hl)
  have hfull := (twin_full_at_most_sifted_add_cutoff (x:=x) hy hQ3).trans (add_le_add_right hs _)
  rw [heq] at h
  exact (not_lt_of_ge h) (hfull.trans_lt (finite_cutoff_slack hy hl))
end TwinBrunSieve.Certificate91
namespace TwinBrunSieve.Certificate91
open Certificate77 MeasureTheory Set Real

noncomputable def countDensity (t : ℝ) := (2/t^2)*(twinPrimeCount t:ℝ)

theorem count_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable countDensity volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hi : ContinuousOn (fun t : ℝ => 2/t^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  exact (integrableOn_mul_sum_Icc pairIndicator (m:=0) ha.le hi.integrableOn_Icc).congr_fun
    (fun t ht => by unfold countDensity; rw [indicator_count (ha.le.trans ht.1)]) measurableSet_Icc

end TwinBrunSieve.Certificate91
namespace TwinBrunSieve.Certificate91
open Certificate77 MeasureTheory Set Real

theorem finite_fourier_pointwise {y : ℝ} (hy : 0<y) (hl : 270≤Real.log y) :
    (twinPrimeCount y:ℝ) < 8*twinConstant*y/(Real.log y*(Real.log y+53/5)) := by
  have hz : twinPrimeCount 0=0 := by
    unfold twinPrimeCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro p hp
    have k := mem_twinPrimeInterval.mp hp
    linarith only [k.2.2.1,k.2.2.2]
  simpa only [zero_add,hz,Nat.sub_zero] using finite_fourier_shift_every_origin (x:=0) (by norm_num) hy hl

end TwinBrunSieve.Certificate91
namespace TwinBrunSieve.Certificate91
open Certificate77 MeasureTheory Set Real Filter Topology

private theorem boundary_vanishes :
    Tendsto (fun b : ℝ => (2/b)*(twinPrimeCount b:ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun b : ℝ => (16*twinConstant)/(Real.log b)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (n:=2) (by decide)).comp Real.tendsto_log_atTop).const_div_atTop _
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 270] with b hb hl
    have hl0 : 0<Real.log b := by linarith
    have hS : 0<Real.log b+53/5 := by positivity
    have hC := twinConstant_pos
    have h := mul_le_mul_of_nonneg_left (finite_fourier_pointwise hb hl).le (show 0≤2/b by positivity)
    apply h.trans
    calc
      _ = 16*twinConstant/(Real.log b*(Real.log b+53/5)) := by field_simp [hb.ne',hl0.ne',hS.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl0)
        (by nlinarith only [hl0.le])

end TwinBrunSieve.Certificate91
