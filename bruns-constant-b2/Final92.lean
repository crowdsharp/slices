import Analytic92
import Bins92
import Pass90Core
import Pass90RankBound
import Pass70Euler
import Pass70Identification
import Mathlib.Data.Complex.ExponentialBounds
import JacobsthalFormal.MertensWeightedAnalyticLimitV224
import JacobsthalFormal.SupportAbelIdentityV215
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import JacobsthalFormal.PrimePowerCorrectionV28
import JacobsthalFormal.PrimePowerUpperCertificateV215
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Pass80Factors
import Pass80Core
import Pass79Evaluator
import Pass78Count
import Pass70Strict
import Pass83Cover
import TwinBrunSieve.TwinPrimeIntervals
import Pass83Tally
import Pass83TallySound
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Pass76Counts
import Mathlib.Analysis.SpecificLimits.Basic
import JacobsthalFormal.PrimeThetaLowerV216
import Pass90FiniteDenominator
import Pass90FiniteCount
import Pass86Finite

set_option maxHeartbeats 500000
set_option maxRecDepth 16384
namespace TwinBrunSieve.Certificate92
open Certificate76 Certificate90Fourier
/-- The explicit shift 11.35, uniformly in the real origin including zero. -/
theorem bootstrap_shift_every_origin {x y : ℝ} (hx : 0≤x) (hy : 0<y) (hl : 440≤Real.log y) :
    ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) <
      8*twinConstant*y/(Real.log y*(Real.log y+227/20)) := by
  change intervalMass x y < countAtShift (227/20) y
  by_contra! h
  have hQ := finite_cutoff_large hy (by linarith : 270≤Real.log y)
  have hQ3 : 3≤regularQ y := by linarith only [hQ]
  have hl0 : 0<Real.log y := by linarith
  have hC := twinConstant_pos
  have hz : 0 < intervalMass x y := (show 0<countAtShift (227/20) y by unfold countAtShift; positivity).trans_le h
  have heq : intervalMass x y = ((twinPrimeInterval x y).card:ℝ) := by rw [intervalMass,twinPrimeCount_difference hx hy.le]
  have hn : (twinPrimeInterval x y).Nonempty := Finset.card_pos.mp (by rw [heq] at hz; exact_mod_cast hz)
  have hs := finite_sifted_bound hy hQ3 hn (finite_loss_bound hx hy hl h)
    (show 0<Real.log y*(Real.log y+11351/1000) by positivity) (finite_denominator finite_codes_total hy hl)
  have hfull := (twin_full_at_most_sifted_add_cutoff (x:=x) hy hQ3).trans (add_le_add_right hs _)
  rw [heq] at h
  exact (not_lt_of_ge h) (hfull.trans_lt (Certificate92Cost.origin_cost hy hl Certificate89.manuscript_constant_interval.1.le (cutoff_le_two_sqrt (by linarith only [finite_length_large hy (by linarith : 250≤Real.log y)]))))
end TwinBrunSieve.Certificate92

namespace TwinBrunSieve.Certificate92
open Certificate77 Certificate91 MeasureTheory Set Real Filter Topology

theorem bootstrap_pointwise {y : ℝ} (hy : 0<y) (hl : 440≤Real.log y) :
    (twinPrimeCount y:ℝ) < 8*twinConstant*y/(Real.log y*(Real.log y+227/20)) := by
  have hz : twinPrimeCount 0=0 := by
    unfold twinPrimeCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro p hp
    have k := mem_twinPrimeInterval.mp hp
    linarith only [k.2.2.1,k.2.2.2]
  simpa only [zero_add,hz,Nat.sub_zero] using bootstrap_shift_every_origin (x:=0) (by norm_num) hy hl

private theorem saved_integrable {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable savedDensity volume a b := by
  have h0 := zero_lt_one.trans ha
  have hc : ContinuousOn savedDensity (Icc a b) :=
    (continuousOn_const.div ((Real.continuousOn_log.mono fun t ht => (h0.trans_le ht.1).ne').pow 3)
      (fun t ht => pow_ne_zero _ (Real.log_pos (ha.trans_le ht.1)).ne')).div continuousOn_id (fun t ht => (h0.trans_le ht.1).ne')
  exact hc.intervalIntegrable_of_Icc hab

end TwinBrunSieve.Certificate92
