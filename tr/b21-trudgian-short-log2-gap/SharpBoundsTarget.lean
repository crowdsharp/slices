import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Record #2972 | b21-platt-trudgian-psi-log2 = 1/1000000 (exact: 1/1000000)
   Contributor: albenweeks (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/commit/a77da3acda78ab9c59681fa490b0366ad2f63df8
   SHA-256: 6155f677d497a128d7e12e11d2b30a16153f5f760ff729126a583766cef677fc
-/


section







/-! Absolutely convergent von Mangoldt series with their complex phases retained.
These identities support quantitative logarithmic-derivative estimates. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def zetaMangoldtCoefficient (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

def zetaNegativeLogDerivative (s : ℂ) : ℂ := -deriv riemannZeta s / riemannZeta s

def zetaMangoldtWeight (σ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ)^σ

/-- The actual analytic logarithmic derivative equals its absolutely convergent series. -/
theorem zetaNegativeLogDerivative_eq_series {s : ℂ} (hs : 1 < s.re) :
    zetaNegativeLogDerivative s = ∑' n, LSeries.term zetaMangoldtCoefficient s n := by
  exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

theorem zetaMangoldt_series_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term zetaMangoldtCoefficient s) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt hs

theorem zetaMangoldtWeight_nonneg (σ : ℝ) (n : ℕ) :
    0 ≤ zetaMangoldtWeight σ n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The norm is independent of the height of the complex argument. -/
theorem zetaMangoldt_term_norm (s : ℂ) (n : ℕ) :
    ‖LSeries.term zetaMangoldtCoefficient s n‖ = zetaMangoldtWeight s.re n := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight]
  · simp [hn, zetaMangoldtCoefficient, zetaMangoldtWeight,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- The real part keeps the oscillatory cosine rather than replacing it by its norm. -/
theorem zetaMangoldt_term_re (s : ℂ) (n : ℕ) :
    (LSeries.term zetaMangoldtCoefficient s n).re =
      zetaMangoldtWeight s.re n * Real.cos (s.im * Real.log n) := by
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hnC]
  simp only [zetaMangoldtCoefficient, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le, Complex.neg_re,
    Complex.neg_im, Complex.mul_im, mul_zero, zero_add, mul_neg]
  rw [Real.cos_neg, zetaMangoldtWeight, Real.rpow_def_of_pos hnR, div_eq_mul_inv,
    ← Real.exp_neg]
  rw [mul_comm s.im (Real.log n)]
  ring_nf

theorem zetaMangoldtWeight_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (zetaMangoldtWeight σ) := by
  have h := (zetaMangoldt_series_summable (s := (σ : ℂ)) hσ).norm
  simpa only [zetaMangoldt_term_norm, Complex.ofReal_re] using h

end
end JacobsthalFormal

end


section


/-! The de la Vallee Poussin positivity inequality for the actual logarithmic
derivative of zeta. All statements below are unconditional on Re(s)>1. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

theorem zetaNegativeLogDerivative_re_series {s : ℂ} (hs : 1 < s.re) :
    (zetaNegativeLogDerivative s).re =
      ∑' n, zetaMangoldtWeight s.re n * Real.cos (s.im * Real.log n) := by
  rw [zetaNegativeLogDerivative_eq_series hs,
    Complex.re_tsum (zetaMangoldt_series_summable hs)]
  exact tsum_congr (zetaMangoldt_term_re s)

theorem zetaNegativeLogDerivative_real_series {σ : ℝ} (hσ : 1 < σ) :
    (zetaNegativeLogDerivative σ).re = ∑' n, zetaMangoldtWeight σ n := by
  simpa using zetaNegativeLogDerivative_re_series (s := (σ : ℂ)) hσ

/-- Positivity on the real axis, with no unspecified convergence domain. -/
theorem zetaNegativeLogDerivative_real_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (zetaNegativeLogDerivative σ).re := by
  rw [zetaNegativeLogDerivative_real_series hσ]
  exact tsum_nonneg (zetaMangoldtWeight_nonneg σ)

/-- The real-axis value dominates the whole vertical line in norm. -/
theorem zetaNegativeLogDerivative_norm_le_real {s : ℂ} (hs : 1 < s.re) :
    ‖zetaNegativeLogDerivative s‖ ≤ (zetaNegativeLogDerivative (s.re : ℂ)).re := by
  rw [zetaNegativeLogDerivative_eq_series hs,
    zetaNegativeLogDerivative_real_series hs]
  simpa only [zetaMangoldt_term_norm] using
    norm_tsum_le_tsum_norm (zetaMangoldt_series_summable hs).norm

theorem zeta_trig_three_four_one (x : ℝ) :
    3 + 4 * Real.cos x + Real.cos (2*x) = 2 * (1+Real.cos x)^2 := by
  rw [Real.cos_two_mul]
  ring

/-- Exact nonnegative-square identity underlying the zero-free-region argument. -/
theorem zetaNegativeLogDerivative_three_four_one_identity {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    3*(zetaNegativeLogDerivative σ).re +
      4*(zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*t)).re +
      (zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*(2*t))).re =
      ∑' n, 2*zetaMangoldtWeight σ n*(1+Real.cos (t*Real.log n))^2 := by
  have hs0 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)) hσ).hasSum).summable
  have hs1 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)+Complex.I*t) (by simpa using hσ)).hasSum).summable
  have hs2 := (Complex.hasSum_re (zetaMangoldt_series_summable
    (s := (σ : ℂ)+Complex.I*(2*t)) (by simpa using hσ)).hasSum).summable
  simp only [zetaMangoldt_term_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, sub_zero,
    add_zero, zero_add, Real.cos_zero, mul_one] at hs0 hs1 hs2
  rw [zetaNegativeLogDerivative_real_series hσ,
    zetaNegativeLogDerivative_re_series (by simpa using hσ),
    zetaNegativeLogDerivative_re_series (by simpa using hσ)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  apply tsum_congr
  intro n
  rw [show 2*t*Real.log n = 2*(t*Real.log n) by ring, Real.cos_two_mul]
  ring

/-- The 3,4,1 inequality used to exclude zeros near the line Re(s)=1. -/
theorem zetaNegativeLogDerivative_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3*(zetaNegativeLogDerivative σ).re +
      4*(zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*t)).re +
      (zetaNegativeLogDerivative ((σ : ℂ)+Complex.I*(2*t))).re := by
  rw [zetaNegativeLogDerivative_three_four_one_identity hσ]
  exact tsum_nonneg (fun n => mul_nonneg
    (mul_nonneg (by norm_num) (zetaMangoldtWeight_nonneg σ n)) (sq_nonneg _))

end
end JacobsthalFormal

end


section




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

end


section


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

end


section






set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportPrimeReciprocal (p : ℕ) : ℝ := if Nat.Prime p then 1/(p : ℝ) else 0
def supportPrimeHarmonic (t : ℝ) : ℝ := supportCumulative supportPrimeReciprocal t
def supportPrimeError (B t : ℝ) : ℝ := supportPrimeHarmonic t - (Real.log (Real.log t)+B)
def supportPrimeWindow (a b : ℝ) : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def supportPrimeWeighted (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ supportPrimeWindow a b, f p/(p : ℝ)

theorem supportPrimeWindow_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ supportPrimeWindow a b ↔ a < p ∧ (p : ℝ) ≤ b ∧ Nat.Prime p := by
  simp only [supportPrimeWindow,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
  tauto

theorem supportPrimeWeighted_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f p*supportPrimeReciprocal p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp only [supportPrimeReciprocal]
  split_ifs <;> simp [div_eq_mul_inv]

theorem support_loglog_hasDeriv {t B : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x)+B) (1/(t*Real.log t)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  convert ((Real.hasDerivAt_log ht0.ne').log hL.ne').add_const B using 1 <;> field_simp <;> ring

theorem support_loglog_deriv_continuous {a b B : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => Real.log (Real.log x)+B)) (Set.Icc a b) := by
  have hc : ContinuousOn (fun x : ℝ => 1/(x*Real.log x)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht
      change t ≠ 0
      linarith [ht.1]
    · intro t ht
      change t*Real.log t ≠ 0
      have ht1 : 1<t := ha.trans_le ht.1
      exact (mul_pos (by linarith) (Real.log_pos ht1)).ne'
  apply hc.congr
  intro t ht
  exact (support_loglog_hasDeriv (B := B) (ha.trans_le ht.1)).deriv

/-- The paper's increasing-weight prime sum comparison, with the error
hypotheses stated explicitly rather than assumed as external axioms. -/
theorem supportPrimeWeighted_upper_increasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportPrimeError B t)
    (hupper : supportPrimeError B b ≤ ε) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f b := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_increasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hinc hlower hupper
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

theorem supportPrimeWeighted_upper_decreasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportPrimeError B t ≤ ε)
    (hlower : -δ ≤ supportPrimeError B a) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f a := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_decreasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hdec hupper hlower
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

end
end JacobsthalFormal

end


section






/-!
The infinite Euler-product correction used in the unbounded Mertens argument.
No prime-harmonic error estimate, prime-distribution theorem, or finite cutoff
certificate is assumed. The constant defined below is specified by its convergent
series; no asymptotic characterization of the prime harmonic sum is asserted.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
open Filter Set
noncomputable section

-- This elementary calculus proof is kept local to avoid importing the older
-- finite-certificate dependency chain through SieveLogRemainderV28.
private theorem JacobsthalFormal_MertensInfiniteCorrectionV224_log_factor_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1-x)-x ≤ x^2/(2*(1-x)) := by
  let f : ℝ → ℝ := fun t => t+t^2/(2*(1-t))+Real.log (1-t)
  have hc : ContinuousOn f (Icc 0 x) := by
    apply ContinuousOn.add
    · exact continuousOn_id.add ((continuousOn_id.pow 2).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by have htx := ht.2; change t ≤ x at htx; change 2 * (1 - t) ≠ 0; nlinarith))
    · exact (continuousOn_const.sub continuousOn_id).log (fun t ht => by change 1 - t ≠ 0; have htx := ht.2; linarith)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc
      (f' := fun t => t^2/(2*(1-t)^2))
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div
        (((hasDerivAt_id t).const_sub 1).const_mul 2) (mul_ne_zero (by norm_num) hn))).add
        (((hasDerivAt_id t).const_sub 1).log hn)
      convert hd.hasDerivWithinAt using 1
      · funext z
        rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hn] <;> ring
    · intro t _
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h := hm (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x ∈ Icc 0 x from ⟨hx0,le_rfl⟩) hx0
  dsimp [f] at h
  norm_num at h
  linarith


/-- The difference between a logarithmic Euler factor and its linear term,
extended by zero at nonprimes. -/
def mertensPrimeCorrection (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

theorem mertensPrimeCorrection_nonneg (p : ℕ) : 0 ≤ mertensPrimeCorrection p := by
  unfold mertensPrimeCorrection
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (p : ℝ) by linarith)
    linarith
  · exact le_rfl

/-- A summable majorant, valid at every integer at least two. -/
theorem mertensPrimeCorrection_le_telescoping {p : ℕ} (hp : 2 ≤ p) :
    mertensPrimeCorrection p ≤ 1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 / (p : ℝ))^2 / (2 * (1 - 1 / (p : ℝ))) =
      1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
    field_simp
    ring
  unfold mertensPrimeCorrection
  split_ifs
  · rw [← he]
    exact JacobsthalFormal_MertensInfiniteCorrectionV224_log_factor_quadratic (by positivity) hx
  · rw [← he]
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- Every finite tail has an endpoint-sensitive telescoping bound. -/
theorem mertensPrimeCorrection_sum_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (∑ j ∈ Finset.range k, mertensPrimeCorrection (j + N)) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb := mertensPrimeCorrection_le_telescoping (show 2 ≤ k + N by omega)
    have he : (((k + 1 + N : ℕ) : ℝ) - 1) = (k + N : ℕ) := by push_cast; ring
    rw [he]
    linarith

/-- The correction series converges by a uniform bound on its nonnegative
partial sums; no analytic information about prime density is needed. -/
theorem mertensPrimeCorrection_summable : Summable mertensPrimeCorrection := by
  have ht : Summable (fun j : ℕ => mertensPrimeCorrection (j + 2)) := by
    apply summable_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + 2))
      (c := (1 / 2 : ℝ))
    intro k
    have h := mertensPrimeCorrection_sum_tail (by omega : 2 ≤ 2) k
    have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    have hn : 0 ≤ 1 / (2 * ((k + 2 : ℕ) - 1 : ℝ)) :=
      div_nonneg (by norm_num) (by linarith)
    have hb := h.trans (sub_le_self _ hn)
    norm_num at hb
    exact hb
  exact (summable_nat_add_iff 2).mp ht

/-- Explicit infinite tail bound, uniform in every integer cutoff. -/
theorem mertensPrimeCorrection_tsum_tail {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑' j : ℕ, mertensPrimeCorrection (j + N)) ∧
    (∑' j : ℕ, mertensPrimeCorrection (j + N)) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  refine ⟨tsum_nonneg (fun j => mertensPrimeCorrection_nonneg (j + N)), ?_⟩
  apply Real.tsum_le_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + N))
  intro k
  have h := mertensPrimeCorrection_sum_tail hN k
  have hpos : 0 ≤ 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + N by omega)
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- The prime Mertens constant specified by the convergent correction series.
Identifying it with a prime-harmonic limit is a separate analytic theorem. -/
def mertensPrimeConstant : ℝ :=
  Real.eulerMascheroniConstant - ∑' p : ℕ, mertensPrimeCorrection p

/-- Actual Euler product over all primes less than the integer endpoint. -/
def mertensPrimeEulerPrefix (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1

def mertensPrimeHarmonicPrefix (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range N, supportPrimeReciprocal p

def mertensPrimeCorrectionTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, mertensPrimeCorrection (j + N)

private theorem JacobsthalFormal_MertensInfiniteCorrectionV224_euler_factor_pos (p : ℕ) :
    0 < (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    apply inv_pos.mpr
    have h := (div_lt_one (show 0 < (p : ℝ) by linarith)).mpr hp1
    linarith
  · norm_num

theorem mertensPrimeEulerPrefix_pos (N : ℕ) : 0 < mertensPrimeEulerPrefix N := by
  exact Finset.prod_pos (fun p _ => JacobsthalFormal_MertensInfiniteCorrectionV224_euler_factor_pos p)

/-- Exact finite product identity before taking the infinite correction. -/
theorem mertensPrimeEulerPrefix_log (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      ∑ p ∈ Finset.range N, mertensPrimeCorrection p := by
  unfold mertensPrimeEulerPrefix mertensPrimeHarmonicPrefix
  rw [Real.log_prod (fun p _ => (JacobsthalFormal_MertensInfiniteCorrectionV224_euler_factor_pos p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold supportPrimeReciprocal mertensPrimeCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The convergent series gives an exact identity, not an assumed asymptotic
formula or a numerical approximation to the Mertens constant. -/
theorem mertensPrimeEulerPrefix_log_exact (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      Real.eulerMascheroniConstant - mertensPrimeConstant - mertensPrimeCorrectionTail N := by
  have h := mertensPrimeCorrection_summable.sum_add_tsum_nat_add N
  rw [mertensPrimeEulerPrefix_log]
  dsimp [mertensPrimeConstant, mertensPrimeCorrectionTail]
  linarith

/-- Strict real cutoff, including at prime endpoints. -/
def mertensPrimeEulerBelow (u : ℝ) : ℝ := mertensPrimeEulerPrefix ⌈u⌉₊
def mertensPrimeHarmonicBelow (u : ℝ) : ℝ := mertensPrimeHarmonicPrefix ⌈u⌉₊
def mertensPrimeErrorBelow (u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + mertensPrimeConstant)

/-- Endpoint semantics: this product includes precisely the primes p < u. -/
theorem mertensPrimeEulerBelow_eq (u : ℝ) :
    mertensPrimeEulerBelow u =
      ∏ p ∈ (Finset.range (Nat.ceil u + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u),
        (1 - 1 / (p : ℝ))⁻¹ := by
  unfold mertensPrimeEulerBelow mertensPrimeEulerPrefix
  rw [Finset.prod_filter, Finset.prod_range_succ]
  have hceil : ¬ ((⌈u⌉₊ : ℕ) : ℝ) < u := not_lt.mpr (Nat.le_ceil u)
  simp only [hceil, and_false, ite_false, mul_one]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hp)
  simp only [hp', and_true]

/-- An explicit real tail estimate. It is stronger than the manuscript's
1 / (2 * (u - 2)) estimate and holds uniformly for u ≥ 2. -/
theorem mertensPrimeCorrectionTail_real {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ mertensPrimeCorrectionTail ⌈u⌉₊ ∧
    mertensPrimeCorrectionTail ⌈u⌉₊ ≤ 1 / (2 * (u - 1)) := by
  have hc : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hN : 2 ≤ ⌈u⌉₊ := by exact_mod_cast (hu.trans hc)
  have h := mertensPrimeCorrection_tsum_tail hN
  refine ⟨h.1, h.2.trans ?_⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The exact connection between the two analytic error terms at a strict
cutoff. The correction is nonnegative and has an unconditional tail bound. -/
theorem mertensPrime_error_identity (u : ℝ) :
    Real.log (mertensPrimeEulerBelow u) - (Real.log (Real.log u) +
      Real.eulerMascheroniConstant) = mertensPrimeErrorBelow u -
        mertensPrimeCorrectionTail ⌈u⌉₊ := by
  unfold mertensPrimeEulerBelow mertensPrimeErrorBelow mertensPrimeHarmonicBelow
  rw [mertensPrimeEulerPrefix_log_exact]
  ring

/-- Transfers a reciprocal-prime lower estimate to the Euler product, with
its precise, now-proved correction cost. The harmonic estimate remains explicit. -/
theorem mertensPrime_log_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.log (Real.log u) + Real.eulerMascheroniConstant - ε - 1 / (2 * (u - 1)) ≤
      Real.log (mertensPrimeEulerBelow u) := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).2
  linarith

/-- The upper transfer does not pay a correction cost. -/
theorem mertensPrime_log_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    Real.log (mertensPrimeEulerBelow u) ≤
      Real.log (Real.log u) + Real.eulerMascheroniConstant + ε := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).1
  linarith

/-- In particular, the strict inequality used by the manuscript holds at
every real cutoff greater than two, without an asymptotic prime hypothesis. -/
theorem mertensPrimeCorrectionTail_manuscript {u : ℝ} (hu : 2 < u) :
    mertensPrimeCorrectionTail ⌈u⌉₊ < 1 / (2 * (u - 2)) := by
  exact (mertensPrimeCorrectionTail_real hu.le).2.trans_lt
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- Compatibility with the existing inclusive prime harmonic sum. -/
theorem mertensPrimeHarmonicPrefix_floor (u : ℝ) :
    mertensPrimeHarmonicPrefix (⌊u⌋₊ + 1) = supportPrimeHarmonic u := by
  unfold mertensPrimeHarmonicPrefix supportPrimeHarmonic supportCumulative
  congr 1
  ext p
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- Compatibility with the existing prime-harmonic error interface. The
product here is inclusive, matching supportPrimeError exactly. -/
theorem mertensPrime_error_identity_inclusive (u : ℝ) :
    Real.log (mertensPrimeEulerPrefix (⌊u⌋₊ + 1)) -
      (Real.log (Real.log u) + Real.eulerMascheroniConstant) =
      supportPrimeError mertensPrimeConstant u - mertensPrimeCorrectionTail (⌊u⌋₊ + 1) := by
  rw [mertensPrimeEulerPrefix_log_exact, mertensPrimeHarmonicPrefix_floor]
  unfold supportPrimeError
  ring

/-- Multiplicative form needed by the unbounded Mertens ladder. -/
theorem mertensPrime_euler_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.exp Real.eulerMascheroniConstant * Real.log u *
      Real.exp (-(ε + 1 / (2 * (u - 1)))) ≤ mertensPrimeEulerBelow u := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_lower_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  have he : Real.log (Real.log u) + Real.eulerMascheroniConstant - ε -
      1 / (2 * (u - 1)) = Real.eulerMascheroniConstant + Real.log (Real.log u) +
      (-(ε + 1 / (2 * (u - 1)))) := by ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log (Real.log_pos hu1),
    Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _)] at h
  exact h

theorem mertensPrime_euler_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    mertensPrimeEulerBelow u ≤
      Real.exp Real.eulerMascheroniConstant * Real.log u * Real.exp ε := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_upper_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  rw [Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _), Real.exp_add, Real.exp_add,
    Real.exp_log (Real.log_pos hu1)] at h
  simpa only [mul_comm (Real.log u)] using h

end
end JacobsthalFormal

end


section




/-! The prime correction series with a real Dirichlet parameter. The same
summable correction at s=1 dominates the entire family s>=1. This justifies
the passage to the boundary without identifying the harmonic limit yet. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The logarithmic correction is increasing on the nonnegative unit interval. -/
theorem mertens_log_correction_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    -Real.log (1-x)-x ≤ -Real.log (1-y)-y := by
  let f : ℝ → ℝ := fun t => -Real.log (1-t)-t
  have hc : ContinuousOn f (Icc 0 y) := by
    exact ((continuousOn_const.sub continuousOn_id).log
      (fun t ht => by change 1 - t ≠ 0; linarith [ht.2])).neg.sub continuousOn_id
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hc
      (f' := fun t => t/(1-t))
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := (((hasDerivAt_id t).const_sub 1).log hn).neg.sub (hasDerivAt_id t)
      convert hd.hasDerivWithinAt using 1
      · funext z; rfl
      · simp only [id_eq]; field_simp [hn] <;> ring
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      exact div_nonneg ht'.1 (by linarith [ht'.2])
  exact hm ⟨hx,hxy⟩ ⟨hx.trans hxy,le_rfl⟩ hxy

/-- Prime reciprocal powers, extended by zero at nonprimes. -/
def mertensPrimeDirichletTerm (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then (p : ℝ)^(-s) else 0

/-- The nonlinear part of a prime Euler factor at exponent s. -/
def mertensDirichletCorrection (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1-(p : ℝ)^(-s))-(p : ℝ)^(-s) else 0

theorem mertens_prime_rpow_bounds {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ)^(-s) ∧ (p : ℝ)^(-s) ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) < 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_, ?_⟩
  · simpa only [Real.rpow_neg_one, one_div] using
      (Real.rpow_le_rpow_of_exponent_le hp1.le (show -s ≤ (-1:ℝ) by linarith))
  · exact (div_lt_one (by linarith)).mpr hp1

theorem mertensDirichletCorrection_one (p : ℕ) :
    mertensDirichletCorrection 1 p = mertensPrimeCorrection p := by
  simp [mertensDirichletCorrection, mertensPrimeCorrection, Real.rpow_neg_one, one_div]

/-- A single fixed summable sequence dominates all s>=1. -/
theorem mertensDirichletCorrection_bounds {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 ≤ mertensDirichletCorrection s p ∧
      mertensDirichletCorrection s p ≤ mertensPrimeCorrection p := by
  unfold mertensDirichletCorrection mertensPrimeCorrection
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    constructor
    · have hl := Real.log_le_sub_one_of_pos (show 0 < 1-(p:ℝ)^(-s) by linarith)
      linarith
    · exact mertens_log_correction_mono h.1 h.2.1 h.2.2
  · exact ⟨le_rfl,le_rfl⟩

theorem mertensDirichletCorrection_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (mertensDirichletCorrection s) :=
  Summable.of_nonneg_of_le (fun p => (mertensDirichletCorrection_bounds hs p).1)
    (fun p => (mertensDirichletCorrection_bounds hs p).2) mertensPrimeCorrection_summable

theorem mertensDirichletCorrection_continuousOn (p : ℕ) :
    ContinuousOn (fun s => mertensDirichletCorrection s p) (Ici 1) := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hc : Continuous (fun s : ℝ => (p:ℝ)^(-s)) :=
      continuous_const.rpow continuous_id.neg (fun _ => Or.inl hp0.ne')
    have he := (((continuousOn_const.sub (hc.continuousOn (s := Ici (1 : ℝ)))).log
        (fun s hs => ne_of_gt (show 0 < 1-(p:ℝ)^(-s) by
          have h := mertens_prime_rpow_bounds hs hp; linarith))).neg.sub hc.continuousOn)
    apply he.congr
    intro s _
    simp only [mertensDirichletCorrection, if_pos hp, Pi.sub_apply, Pi.neg_apply]
  · simpa only [mertensDirichletCorrection, if_neg hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ici 1))

/-- Uniform domination proves continuity even at the boundary exponent 1. -/
theorem mertensDirichletCorrection_tsum_continuousOn :
    ContinuousOn (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (Ici 1) := by
  apply continuousOn_tsum mertensDirichletCorrection_continuousOn mertensPrimeCorrection_summable
  intro p s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mertensDirichletCorrection_bounds hs p).1]
  exact (mertensDirichletCorrection_bounds hs p).2

/-- The right-hand boundary value is the original convergent correction series. -/
theorem mertensDirichletCorrection_tsum_tendsto_one :
    Tendsto (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (𝓝[>] 1)
      (𝓝 (Real.eulerMascheroniConstant-mertensPrimeConstant)) := by
  have h := (mertensDirichletCorrection_tsum_continuousOn.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  simpa only [ContinuousWithinAt, mertensDirichletCorrection_one, mertensPrimeConstant,
    sub_sub_cancel] using h

theorem mertensPrimeDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (mertensPrimeDirichletTerm s) := by
  apply Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
  · unfold mertensPrimeDirichletTerm
    split_ifs <;> positivity
  · unfold mertensPrimeDirichletTerm
    split_ifs
    · exact le_rfl
    · positivity

end
end JacobsthalFormal

end


section



/-! An exact logarithmic Euler-product identity for real s>1. The prime sum
and the correction series are proved summable before their limits are used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The real zeta series; only its convergent domain s>1 is used below. -/
def mertensDirichletZeta (s : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ)^(-s)

/-- The absolutely convergent prime Dirichlet sum for s>1. -/
def mertensPrimeDirichletSum (s : ℝ) : ℝ := ∑' p, mertensPrimeDirichletTerm s p

def mertensDirichletEulerPrefix (s : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1

theorem mertensDirichletZeta_pos {s : ℝ} (hs : 1 < s) : 0 < mertensDirichletZeta s := by
  apply (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).tsum_pos
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) (i := 1)
  simp

/-- Removing the zero term gives the conventional positive-integer zeta series. -/
theorem mertensDirichletZeta_shift {s : ℝ} (hs : 1 < s) :
    mertensDirichletZeta s = ∑' n : ℕ, 1/(n+1:ℝ)^s := by
  unfold mertensDirichletZeta
  have hsum := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsum
  rw [← hsum]
  simp only [Nat.cast_zero, Real.zero_rpow (show -s ≠ 0 by linarith), zero_add]
  apply tsum_congr
  intro n
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem JacobsthalFormal_MertensDirichletEulerV224_factor_pos {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 < (if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1) := by
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    exact inv_pos.mpr (by linarith)
  · norm_num

theorem mertensDirichletEulerPrefix_pos {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    0 < mertensDirichletEulerPrefix s N :=
  Finset.prod_pos (fun p _ => JacobsthalFormal_MertensDirichletEulerV224_factor_pos hs p)

theorem mertensDirichletEulerPrefix_log {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    Real.log (mertensDirichletEulerPrefix s N) =
      (∑ p ∈ Finset.range N, mertensPrimeDirichletTerm s p) +
      ∑ p ∈ Finset.range N, mertensDirichletCorrection s p := by
  unfold mertensDirichletEulerPrefix
  rw [Real.log_prod (fun p _ => (JacobsthalFormal_MertensDirichletEulerV224_factor_pos hs p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold mertensPrimeDirichletTerm mertensDirichletCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The finite prime products converge to the actual real zeta series. -/
theorem mertensDirichletEulerPrefix_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (mertensDirichletEulerPrefix s) atTop (𝓝 (mertensDirichletZeta s)) := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => (n:ℝ)^(-s)
    map_zero' := by simpa using Real.zero_rpow (show -s ≠ 0 by linarith)
    map_one' := by simp
    map_mul' := fun m n => by
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum : Summable (fun n => ‖f n‖) :=
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).norm
  have h := EulerProduct.eulerProduct_completely_multiplicative hsum
  apply h.congr'
  filter_upwards with N
  simp only [mertensDirichletEulerPrefix, Nat.primesBelow, Finset.prod_filter]
  rfl

/-- Exact identity for the convergent prime sum and nonlinear correction. -/
theorem mertensDirichletZeta_log {s : ℝ} (hs : 1 < s) :
    Real.log (mertensDirichletZeta s) = mertensPrimeDirichletSum s +
      ∑' p, mertensDirichletCorrection s p := by
  have hlog := (Real.continuousAt_log (mertensDirichletZeta_pos hs).ne').tendsto.comp
    (mertensDirichletEulerPrefix_tendsto hs)
  have hsum := (mertensPrimeDirichletTerm_summable hs).hasSum.tendsto_sum_nat.add
    (mertensDirichletCorrection_summable hs.le).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique hlog
  exact hsum.congr' (Eventually.of_forall (fun N =>
    (mertensDirichletEulerPrefix_log hs.le N).symm))

end
end JacobsthalFormal

end


section




/-! Uniform quantitative bounds in the open right half-plane. These are genuine
estimates of zeta and its logarithmic derivative, not prime-distribution
hypotheses. They do not yet give a zero-free region to the left of Re(s)=1. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Integral comparison gives an explicit upper bound at every real σ>1. -/
theorem zeta_real_series_upper {σ : ℝ} (hσ : 1 < σ) :
    mertensDirichletZeta σ ≤ σ/(σ-1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  rw [← mertensDirichletZeta_shift hσ] at h
  have hp : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n+1) σ)
  have he : σ/(σ-1) = 1+1/(σ-1) := by field_simp [ne_of_gt (sub_pos.mpr hσ)] <;> ring
  rw [he]
  nlinarith only [h, mul_nonneg (show 0 ≤ σ by linarith) hp]

/-- A uniform coefficient bound controls the full complex series. -/
theorem zeta_bounded_coefficient_norm {f : ℕ → ℂ} {s : ℂ}
    (hs : 1 < s.re) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖LSeries f s‖ ≤ mertensDirichletZeta s.re := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs
  have hmaj : Summable (fun n : ℕ => (n : ℝ)^(-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  apply hsum.norm.tsum_le_tsum _ hmaj
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (show -s.re ≠ 0 by linarith)]
  · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg _)]
    simpa only [one_div] using
      div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)

/-- Explicit vertical-line upper bound for the actual zeta function. -/
theorem zeta_norm_upper {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ s.re/(s.re-1) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (zeta_bounded_coefficient_norm hs (fun _ => by simp)).trans
    (zeta_real_series_upper hs)

/-- The Mobius inverse supplies a quantitative lower bound, uniform in height. -/
theorem zeta_norm_lower {s : ℂ} (hs : 1 < s.re) :
    (s.re-1)/s.re ≤ ‖riemannZeta s‖ := by
  let μ : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hm : ∀ n, ‖μ n‖ ≤ 1 := by
    intro n
    change ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hmul : riemannZeta s * LSeries μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hb := (zeta_bounded_coefficient_norm hs hm).trans (zeta_real_series_upper hs)
  have hnorm : 1 = ‖riemannZeta s‖ * ‖LSeries μ s‖ := by
    simpa only [norm_mul, norm_one] using (congrArg norm hmul).symm
  have h := mul_le_mul_of_nonneg_left hb (norm_nonneg (riemannZeta s))
  rw [← hnorm] at h
  have hden : 0 < s.re-1 := sub_pos.mpr hs
  have hσ : 0 < s.re := lt_trans zero_lt_one hs
  apply (div_le_iff₀ hσ).mpr
  have h' := (le_div_iff₀ hden).mp (show 1 ≤ (‖riemannZeta s‖*s.re)/(s.re-1) by
    simpa only [mul_div_assoc] using h)
  simpa using h'

/-- Explicit absolute convergence majorant for the von Mangoldt weights. -/
theorem zetaMangoldtWeight_le_power {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    zetaMangoldtWeight σ n ≤
      (2/(σ-1))*(n : ℝ)^(-((σ+1)/2)) := by
  by_cases hn : n = 0
  · subst n
    simp [zetaMangoldtWeight, Real.zero_rpow (show -((σ+1)/2) ≠ 0 by linarith)]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hδ : 0 < (σ-1)/2 := by linarith
  have hlog := Real.log_le_rpow_div hnR.le hδ
  have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
  have hpow : 0 ≤ (n : ℝ)^σ := Real.rpow_nonneg hnR.le _
  calc
    zetaMangoldtWeight σ n ≤ ((n : ℝ)^((σ-1)/2)/((σ-1)/2))/(n : ℝ)^σ :=
      div_le_div_of_nonneg_right (hΛ.trans hlog) hpow
    _ = (2/(σ-1))*(n : ℝ)^(-((σ+1)/2)) := by
      rw [div_right_comm, ← Real.rpow_sub hnR]
      rw [show (σ-1)/2-σ = -((σ+1)/2) by ring]
      field_simp <;> ring

/-- A fully explicit logarithmic-derivative bound, uniform over every height. -/
theorem zetaNegativeLogDerivative_norm_upper {s : ℂ} (hs : 1 < s.re) :
    ‖zetaNegativeLogDerivative s‖ ≤ 2*(s.re+1)/(s.re-1)^2 := by
  have hmid : 1 < (s.re+1)/2 := by linarith
  have hc : 0 ≤ 2/(s.re-1) := div_nonneg (by norm_num) (sub_pos.mpr hs).le
  have hsum := (Real.summable_nat_rpow.mpr (show -((s.re+1)/2) < -1 by linarith)).mul_left
    (2/(s.re-1))
  have h := (zetaMangoldtWeight_summable hs).tsum_le_tsum (zetaMangoldtWeight_le_power hs) hsum
  rw [tsum_mul_left] at h
  have h' := mul_le_mul_of_nonneg_left (zeta_real_series_upper hmid) hc
  have hbound := (zetaNegativeLogDerivative_norm_le_real hs).trans
    ((zetaNegativeLogDerivative_real_series hs).le.trans (h.trans h'))
  have hden : s.re - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hratio : (s.re + 1) / 2 / ((s.re + 1) / 2 - 1) =
      (s.re + 1) / (s.re - 1) := by
    rw [show (s.re + 1) / 2 - 1 = (s.re - 1) / 2 by ring,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hratio] at hbound
  convert hbound using 1
  rw [pow_two]
  field_simp [hden] <;> ring

end
end JacobsthalFormal

end


section




/-! Entire Euler-summation cells and a summable bound on every right half-plane
Re(s)>=delta>0. Multiplication by s-1 removes the apparent pole in each cell. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def zetaEulerCell (n : ℕ) (s : ℂ) : ℂ :=
  (s-1)*(n+1:ℂ)^(-s)+(n+2:ℂ)^(1-s)-(n+1:ℂ)^(1-s)

theorem zetaEulerCell_differentiable (n : ℕ) : Differentiable ℂ (zetaEulerCell n) := by
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  exact ((differentiable_id.sub_const 1).mul
    (differentiable_id.neg.const_cpow (.inl h1))).add
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h2)) |>.sub
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h1))

theorem zetaEulerCell_one (n : ℕ) : zetaEulerCell n 1 = 0 := by
  simp [zetaEulerCell]

theorem zeta_real_cpow_hasDeriv {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) (-s*(x:ℂ)^(-s-1)) x := by
  simpa using ((hasDerivAt_id (x:ℂ)).cpow_const
    (c := -s) (by simp [Complex.slitPlane, hx])).comp_ofReal

/-- A single power changes by at most its explicit derivative bound across a unit cell. -/
theorem zetaEuler_power_difference {s : ℂ} (hs : 0 < s.re) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (n+1:ℝ) (n+2)) :
    ‖(n+1:ℂ)^(-s)-(x:ℂ)^(-s)‖ ≤ ‖s‖*(n+1:ℝ)^(-s.re-1) := by
  have hn : (0:ℝ) < n+1 := by positivity
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y:ℂ)^(-s))
    (f' := fun y : ℝ => -s*(y:ℂ)^(-s-1))
    (a := (n+1:ℝ)) (b := n+2)
    (C := ‖s‖*(n+1:ℝ)^(-s.re-1))
    (fun y hy => (zeta_real_cpow_hasDeriv (lt_of_lt_of_le hn hy.1) s).hasDerivWithinAt)
    (by
      intro y hy
      simp only [norm_mul, norm_neg]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hn hy.1)]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn hy.1 (by linarith)) (norm_nonneg s)) x hx
  have hlen : x-(n+1) ≤ 1 := by linarith [hx.2]
  have hC : 0 ≤ ‖s‖*(n+1:ℝ)^(-s.re-1) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left hlen hC)
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    mul_one, norm_sub_rev] using h'

/-- Exact cell formula; the s=1 case is handled separately, without dividing by zero. -/
theorem zetaEulerCell_integral (n : ℕ) (s : ℂ) :
    zetaEulerCell n s = (s-1)*
      ∫ x : ℝ in (n+1)..(n+2), ((n+1:ℂ)^(-s)-(x:ℂ)^(-s)) := by
  by_cases hs : s = 1
  · subst s
    simp [zetaEulerCell_one]
  have hn : (0:ℝ) ∉ uIcc (n+1:ℝ) (n+2) := by
    rw [uIcc_of_le (by linarith)]
    intro h
    have := h.1
    have hp : (0:ℝ) < n+1 := by positivity
    linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume (n+1) (n+2) :=
    intervalIntegrable_cpow (.inr hn)
  rw [integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    integral_cpow (.inr ⟨by exact fun h => hs (neg_injective h), hn⟩)]
  simp only [show (n+2:ℝ)-(n+1) = 1 by ring, one_smul,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_one, zetaEulerCell]
  have he : -s+1 = -(s-1) := by ring
  rw [he, show 1-s = -(s-1) by ring]
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne, sub_ne_zero.mpr (Ne.symm hs)]
  ring

/-- The bound is summable already for Re(s)>0, including to the left of 1. -/
theorem zetaEulerCell_norm_bound {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖zetaEulerCell n s‖ ≤ ‖s-1‖*‖s‖*(n+1:ℝ)^(-s.re-1) := by
  rw [zetaEulerCell_integral, norm_mul]
  have h := norm_integral_le_of_norm_le_const (a := (n+1:ℝ)) (b := n+2)
    (f := fun x : ℝ => (n+1:ℂ)^(-s)-(x:ℂ)^(-s))
    (C := ‖s‖*(n+1:ℝ)^(-s.re-1)) (by
      intro x hx
      rw [uIoc_of_le (show (n+1:ℝ) ≤ n+2 by linarith)] at hx
      exact zetaEuler_power_difference hs n (Ioc_subset_Icc_self hx))
  simp only [show (n+2:ℝ)-(n+1) = 1 by ring, abs_one, mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg (s-1))).trans_eq (by ring)

theorem zetaEulerCell_summable {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => zetaEulerCell n s) := by
  have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-1 < -1))
  apply Summable.of_norm
  exact (h.mul_left (‖s-1‖*‖s‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (zetaEulerCell_norm_bound hs)

end
end JacobsthalFormal

end


section






/-! Analytic continuation of the convergent Euler-cell series to Re(s)>0,
identified with the actual zeta function after removal of its pole. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter
open scoped BigOperators Topology
noncomputable section

def zetaEulerRegularized (s : ℂ) : ℂ := 1+∑' n, zetaEulerCell n s

def zetaPoleRemoved : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1

theorem zetaEulerRegularized_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaEulerRegularized s := by
  let U : Set ℂ := {w | s.re/2 < w.re ∧ ‖w‖ < ‖s‖+1 ∧ ‖w-1‖ < ‖s-1‖+1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  have hsU : s ∈ U := by dsimp [U]; constructor <;> [linarith; constructor <;> linarith]
  have hsum : Summable (fun n : ℕ => (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-s.re/2-1)) := by
    have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re/2-1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re/2-1 < -1))
    exact h.mul_left _
  have hb : ∀ n (w : ℂ), w ∈ U → ‖zetaEulerCell n w‖ ≤
      (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-s.re/2-1) := by
    intro n w hw
    have hp : 0 < w.re := by have := hw.1; dsimp [U] at hw; linarith
    apply (zetaEulerCell_norm_bound hp n).trans
    have hw1 := hw.1
    have hw2 := hw.2.1.le
    have hw3 := hw.2.2.le
    calc
      _ ≤ (‖s-1‖+1)*(‖s‖+1)*(n+1:ℝ)^(-w.re-1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hw3 hw2 (norm_nonneg _) (by positivity))
          (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)) (by positivity)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun n => (zetaEulerCell_differentiable n).differentiableOn) hU hb
  exact (differentiableAt_const (1:ℂ)).add (hd.differentiableAt (hU.mem_nhds hsU))

private theorem JacobsthalFormal_ZetaEulerContinuationV224_poleRemoved_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleRemoved s := by
  apply DifferentiableAt.congr_of_eventuallyEq
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs))
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact Function.update_of_ne hz _ _

/-- The pole-removed function is analytic also at 1, using the proved residue. -/
theorem zetaPoleRemoved_differentiable : Differentiable ℂ zetaPoleRemoved := by
  intro s
  by_cases hs : s = 1
  · subst s
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (f := zetaPoleRemoved) ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact JacobsthalFormal_ZetaEulerContinuationV224_poleRemoved_differentiableAt_of_ne hz
    · simpa only [zetaPoleRemoved, continuousAt_update_same] using riemannZeta_residue_one
  · exact JacobsthalFormal_ZetaEulerContinuationV224_poleRemoved_differentiableAt_of_ne hs

/-- Finite telescoping identity, valid at every complex exponent. -/
theorem zetaEulerCell_partial_sum (N : ℕ) (s : ℂ) :
    1+∑ n ∈ Finset.range N, zetaEulerCell n s =
      (s-1)*(∑ n ∈ Finset.range N, (n+1:ℂ)^(-s))+(N+1:ℂ)^(1-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← add_assoc, ih]
    simp only [zetaEulerCell, Nat.cast_add, Nat.cast_one]
    have he : (N:ℂ)+1+1 = N+2 := by ring
    rw [he]
    ring

/-- Identification in the half-plane of absolute Dirichlet convergence. -/
theorem zetaEulerRegularized_eq_right {s : ℂ} (hs : 1 < s.re) :
    zetaEulerRegularized s = zetaPoleRemoved s := by
  have hs0 : 0 < s.re := by linarith
  have hpow : Tendsto (fun N : ℕ => (N+1:ℂ)^(1-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp ht
    convert h using 1
    ext N
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.sub_re, Complex.one_re, neg_sub, Function.comp_apply] using
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (1-s)
  have hsum : Summable (fun n : ℕ => (n+1:ℂ)^(-s)) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa only [Nat.cast_add, Nat.cast_one, one_div, ← Complex.cpow_neg] using h
  have hval : (∑' n : ℕ, (n+1:ℂ)^(-s)) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp only [one_div, Complex.cpow_neg]
  have hlim := (hsum.hasSum.tendsto_sum_nat.const_mul (s-1)).add hpow
  rw [hval, add_zero] at hlim
  have hleft := (zetaEulerCell_summable hs0).hasSum.tendsto_sum_nat.const_add 1
  have he := tendsto_nhds_unique hleft
    (hlim.congr' (Eventually.of_forall (fun N => (zetaEulerCell_partial_sum N s).symm)))
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  simpa only [zetaEulerRegularized, zetaPoleRemoved, Function.update_of_ne hne] using he

/-- The series represents the actual pole-removed zeta function on Re(s)>0. -/
theorem zetaEulerRegularized_eq_poleRemoved {s : ℂ} (hs : 0 < s.re) :
    zetaEulerRegularized s = zetaPoleRemoved s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ zetaEulerRegularized U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun z hz => (zetaEulerRegularized_differentiableAt hz).differentiableWithinAt
  have hB : AnalyticOnNhd ℂ zetaPoleRemoved U := fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have hconn : IsPreconnected U := by
    exact ((convex_Ioi (0:ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hU₁ : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : zetaEulerRegularized =ᶠ[𝓝 (2:ℂ)] zetaPoleRemoved := by
    filter_upwards [hU₁.mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact zetaEulerRegularized_eq_right hz
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconn (by norm_num [U] : (2:ℂ) ∈ U) he hs

end
end JacobsthalFormal

end


section


/-! Quantitative continuation bounds and explicit disk data for a later local
zero estimate. The disk crosses Re(s)=1 and the pole is removed analytically. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
open scoped BigOperators
noncomputable section

/-- A quantitative bound for the entire pole-removed function on Re(s)>0. -/
theorem zetaPoleRemoved_sub_one_bound {s : ℂ} (hs : 0 < s.re) :
    ‖zetaPoleRemoved s-1‖ ≤ ‖s-1‖*‖s‖*((s.re+1)/s.re) := by
  rw [← zetaEulerRegularized_eq_poleRemoved hs, zetaEulerRegularized, add_sub_cancel_left]
  have hpow : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-1 < -1))
  have hsum := (zetaEulerCell_summable hs).norm.tsum_le_tsum (zetaEulerCell_norm_bound hs)
   (hpow.mul_left (‖s-1‖*‖s‖))
  rw [tsum_mul_left] at hsum
  have he : (∑' n : ℕ, (n+1:ℝ)^(-s.re-1)) = mertensDirichletZeta (s.re+1) := by
    rw [mertensDirichletZeta_shift (by linarith)]
    apply tsum_congr
    intro n
    rw [show -s.re-1 = -(s.re+1) by ring, Real.rpow_neg (by positivity), one_div]
  rw [he] at hsum
  have h := zeta_real_series_upper (σ := s.re+1) (by linarith)
  simp only [add_sub_cancel_right] at h
  exact (norm_tsum_le_tsum_norm (zetaEulerCell_summable hs).norm).trans
    (hsum.trans (mul_le_mul_of_nonneg_left h (by positivity)))

/-- The pole-subtracted zeta function is controlled also for 0<Re(s)<=1. -/
theorem zeta_sub_pole_norm_bound {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s-1/(s-1)‖ ≤ ‖s‖*((s.re+1)/s.re) := by
  have h := zetaPoleRemoved_sub_one_bound hs
  rw [zetaPoleRemoved, Function.update_of_ne hne] at h
  have hden : s-1 ≠ 0 := sub_ne_zero.mpr hne
  have he : (s-1)*(riemannZeta s-1/(s-1)) = (s-1)*riemannZeta s-1 := by
    field_simp <;> ring
  rw [← he, norm_mul, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hden)).mp h

/-- Explicit growth bound for the actual zeta function throughout Re(s)>0, off its pole. -/
theorem zeta_norm_upper_positive_re {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1/‖s-1‖+‖s‖*((s.re+1)/s.re) := by
  have h := norm_add_le (riemannZeta s-1/(s-1)) (1/(s-1))
  rw [sub_add_cancel] at h
  have hi : ‖(1:ℂ)/(s-1)‖ = 1/‖s-1‖ := by simp
  rw [hi] at h
  linarith [zeta_sub_pole_norm_bound hs hne]

private theorem JacobsthalFormal_ZetaContinuationBoundsV224_disk_geometry (t : ℝ) {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    (1/2:ℝ) ≤ w.re ∧ ‖w‖ ≤ |t|+4 ∧ ‖w-1‖ ≤ |t|+3 := by
  have hd : ‖w-((2:ℂ)+Complex.I*t)‖ ≤ 3/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hc : ‖(2:ℂ)+Complex.I*t‖ ≤ 2+|t| := by
    simpa using norm_add_le (2:ℂ) (Complex.I*t)
  have hc1 : ‖((2:ℂ)+Complex.I*t)-1‖ ≤ 1+|t| := by
    have he : ((2:ℂ)+Complex.I*t)-1 = 1+Complex.I*t := by ring
    rw [he]
    simpa using norm_add_le (1:ℂ) (Complex.I*t)
  have hr := RCLike.re_le_norm (((2:ℂ)+Complex.I*t)-w)
  change (((2:ℂ)+Complex.I*t)-w).re ≤ ‖((2:ℂ)+Complex.I*t)-w‖ at hr
  have hd' : ‖((2:ℂ)+Complex.I*t)-w‖ ≤ 3/2 := by simpa only [norm_sub_rev] using hd
  have hn := norm_add_le (w-((2:ℂ)+Complex.I*t)) ((2:ℂ)+Complex.I*t)
  rw [sub_add_cancel] at hn
  have hn1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)-1)
  rw [sub_add_sub_cancel] at hn1
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero] at hr
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit upper bound on a radius-3/2 disk about 2+it, for every real height. -/
theorem zetaPoleRemoved_disk_upper (t : ℝ) {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved w‖ ≤ 1+3*(|t|+3)*(|t|+4) := by
  obtain ⟨hσ,hw0,hw1⟩ := JacobsthalFormal_ZetaContinuationBoundsV224_disk_geometry t hw
  have hp : 0 < w.re := by linarith
  have hrat : (w.re+1)/w.re ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
  have hbound := zetaPoleRemoved_sub_one_bound hp
  have hprod : ‖w-1‖*‖w‖*((w.re+1)/w.re) ≤ (|t|+3)*(|t|+4)*3 := by
    gcongr
  have htri := norm_add_le (zetaPoleRemoved w-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at htri
  nlinarith

/-- A uniform nonzero center value for the same disks. -/
theorem zetaPoleRemoved_disk_center_lower (t : ℝ) :
    (1/2:ℝ) ≤ ‖zetaPoleRemoved ((2:ℂ)+Complex.I*t)‖ := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hre : c.re = 2 := by simp [c]
  have hne : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hre] at this
  have hz := zeta_norm_lower (s := c) (by rw [hre]; norm_num)
  rw [hre] at hz
  norm_num at hz
  have hc : (1:ℝ) ≤ ‖c-1‖ := by
    have h := RCLike.re_le_norm (c-1)
    change (c-1).re ≤ ‖c-1‖ at h
    simpa only [Complex.sub_re, Complex.one_re, hre, sub_self, show (2:ℝ)-1 = 1 by norm_num] using h
  change (1/2:ℝ) ≤ ‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved, Function.update_of_ne hne, norm_mul]
  have h := mul_le_mul hc hz (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg (c-1))
  simpa using h

/-- A concrete nonvanishing margin around the removed pole. -/
theorem zetaPoleRemoved_near_one_lower {s : ℂ} (hs : ‖s-1‖ ≤ (1/4:ℝ)) :
    (13/48:ℝ) ≤ ‖zetaPoleRemoved s‖ := by
  have hr := RCLike.re_le_norm (1-s)
  change (1-s).re ≤ ‖1-s‖ at hr
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.one_re] at hr
  have hσ : (3/4:ℝ) ≤ s.re := by linarith
  have hp : 0 < s.re := by linarith
  have hn := norm_add_le (s-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at hn
  have hn' : ‖s‖ ≤ (5/4:ℝ) := by linarith
  have hrat : (s.re+1)/s.re ≤ (7/3:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  have hprod : ‖s-1‖*‖s‖*((s.re+1)/s.re) ≤ (1/4:ℝ)*(5/4)*(7/3) := by
    gcongr
  have hb := zetaPoleRemoved_sub_one_bound hp
  have ht := norm_add_le (1-zetaPoleRemoved s) (zetaPoleRemoved s)
  rw [sub_add_cancel, norm_one, norm_sub_rev] at ht
  linarith

/-- Explicit zero-free disk crossing Re(s)=1; s=1 remains an excluded pole. -/
theorem zeta_ne_zero_near_one {s : ℂ} (hs : ‖s-1‖ ≤ (1/4:ℝ)) (hne : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := zetaPoleRemoved_near_one_lower hs
  rw [zetaPoleRemoved, Function.update_of_ne hne, hz, mul_zero, norm_zero] at h
  norm_num at h

end
end JacobsthalFormal

end


section




/-! Finite zeros and finite analytic multiplicities of a nonzero entire function.
The compact-set statement includes zeros on the boundary. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter Function
open scoped Topology
noncomputable section

/-- A nonzero entire function cannot vanish on a neighborhood. -/
theorem entire_not_locally_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : ¬ ∀ᶠ z in 𝓝 a, f z = 0 := by
  intro h
  obtain ⟨c, hc⟩ := hne
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  exact hc (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ a) h (mem_univ c))

/-- Every zero is isolated, including points on a later counting boundary. -/
theorem entire_eventually_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  exact (hf.analyticAt a).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (entire_not_locally_zero hf hne a)

/-- A compact set contains only finitely many zeros of a nonzero entire function. -/
theorem entire_finite_zeros_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | f z = 0}.Finite := by
  by_contra hinf
  have hc : IsCompact {z ∈ K | f z = 0} :=
    hK.inter_right (isClosed_eq hf.continuous continuous_const)
  obtain ⟨a, _, ha⟩ := exists_nhds_ne_inf_principal_neBot hc hinf
  have hz : ∃ᶠ z in 𝓝[≠] a, z ∈ {z ∈ K | f z = 0} :=
    frequently_iff_neBot.mpr ha
  exact hz ((entire_eventually_ne_zero hf hne a).mono
    (fun z h hz => h hz.2))

/-- Natural-valued analytic order; finiteness is proved for nonzero entire functions. -/
def entireMultiplicity (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a : ℂ) : ℕ :=
  (analyticOrderAt f a).toNat

/-- The natural order loses no information: the analytic order is finite. -/
theorem entireMultiplicity_eq_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    (entireMultiplicity f hf a : ENat) = analyticOrderAt f a := by
  exact ENat.coe_toNat ((analyticOrderAt_eq_top (f := f) (z₀ := a)).not.mpr
    (entire_not_locally_zero hf hne a))

/-- The canonical order has the usual local analytic factorization. -/
theorem entireMultiplicity_local_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^entireMultiplicity f hf a * g z := by
  simpa only [smul_eq_mul] using
    ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := entireMultiplicity f hf a)).mp
      (entireMultiplicity_eq_order hf hne a).symm

/-- Positive multiplicity is equivalent to being an actual zero. -/
theorem entireMultiplicity_pos_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : 0 < entireMultiplicity f hf a ↔ f a = 0 := by
  obtain ⟨g, _, hg, he⟩ := entireMultiplicity_local_factor hf hne a
  have he' := Filter.EventuallyEq.eq_of_nhds he
  constructor
  · intro hn
    simpa [hn.ne'] using he'
  · intro hz
    by_contra hn
    have hn' : entireMultiplicity f hf a = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hz, sub_self, hn', pow_zero, one_mul] at he'
    exact hg he'.symm

private theorem JacobsthalFormal_EntireZeroMultiplicityV224_entire_iterate_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) (n : ℕ) : Differentiable ℂ ((swap dslope a)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (show univ ∈ 𝓝 a from univ_mem)).mpr ih.differentiableOn)

/-- Removing the full multiplicity of one zero produces an entire quotient,
nonvanishing at that point, with an identity valid on the whole plane. -/
theorem entireMultiplicity_global_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z-a)^entireMultiplicity f hf a * g z := by
  obtain ⟨p, hp⟩ := hf.analyticAt a
  have hpne : p ≠ 0 := (entire_not_locally_zero hf hne a).imp hp.locally_zero_iff.mpr
  let g : ℂ → ℂ := (swap dslope a)^[p.order] f
  have hg : Differentiable ℂ g := JacobsthalFormal_EntireZeroMultiplicityV224_entire_iterate_dslope hf a p.order
  have hga : g a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hpne
  have he : ∀ᶠ z in 𝓝 a, f z = (z-a)^p.order * g z := by
    simpa only [g, smul_eq_mul] using
      Eventually.of_forall hp.eq_pow_order_mul_iterate_dslope
  have ho : entireMultiplicity f hf a = p.order := by
    have ho' := ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := p.order)).mpr
      ⟨g, hg.analyticAt a, hga, by simpa only [smul_eq_mul] using he⟩
    simpa [entireMultiplicity, ho']
  refine ⟨g, hg, hga, ?_⟩
  have hprod : Differentiable ℂ (fun z => (z-a)^p.order*g z) :=
    ((differentiable_id.sub_const a).pow p.order).mul hg
  have hglobal := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hf.analyticAt z) (fun z _ => hprod.analyticAt z) he
  intro z
  simpa only [ho] using congrFun hglobal z

end
end JacobsthalFormal

end


section


/-! Exact removal of finitely many zeros with their analytic multiplicities. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter Function
open scoped Topology BigOperators
noncomputable section

/-- Multiplication by a local analytic unit preserves the canonical multiplicity. -/
theorem entireMultiplicity_eq_of_unit {f g u : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgne : ∃ c, g c ≠ 0) {a : ℂ} (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (he : ∀ᶠ z in 𝓝 a, f z = u z * g z) :
    entireMultiplicity f hf a = entireMultiplicity g hg a := by
  obtain ⟨v, hv, hva, hev⟩ := entireMultiplicity_local_factor hg hgne a
  have ho : analyticOrderAt f a = (entireMultiplicity g hg a : ENat) := by
    apply ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := _)).mpr
    refine ⟨fun z => u z * v z, hu.mul hv, mul_ne_zero hua hva, ?_⟩
    filter_upwards [he, hev] with z hz hvz
    simp only [smul_eq_mul]
    rw [hz, hvz]
    ring
  simp only [entireMultiplicity, ho, ENat.toNat_coe]

/-- The zero polynomial of a finite set, retaining the multiplicities of f. -/
def entireZeroProduct (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ a ∈ S, (z-a)^entireMultiplicity f hf a

/-- A finite collection of complete zero factors can be removed globally. -/
theorem entire_finite_factor (S : Finset ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ c, f c ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ a ∈ S, g a ≠ 0) ∧
      ∀ z, f z = entireZeroProduct f hf S z * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, by simp [entireZeroProduct]⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg, hga, he⟩ := entireMultiplicity_global_factor hf hne a
    obtain ⟨q, hq, hqS, hqeq⟩ := ih hg ⟨a, hga⟩
    have hqa : q a ≠ 0 := by
      intro h
      exact hga (by rw [hqeq a, h, mul_zero])
    have hm : ∀ b ∈ S, entireMultiplicity f hf b = entireMultiplicity g hg b := by
      intro b hb
      have hba : b ≠ a := by intro h; exact ha (h ▸ hb)
      exact entireMultiplicity_eq_of_unit hf hg ⟨a, hga⟩
        (((differentiable_id.sub_const a).pow _).analyticAt b)
        (pow_ne_zero _ (sub_ne_zero.mpr hba)) (Filter.Eventually.of_forall he)
    refine ⟨q, hq, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hqa
      · exact hqS b hb
    · intro z
      rw [he z, hqeq z]
      simp only [entireZeroProduct, Finset.prod_insert ha]
      have hp : (∏ b ∈ S, (z-b)^entireMultiplicity f hf b) =
          ∏ b ∈ S, (z-b)^entireMultiplicity g hg b := by
        apply Finset.prod_congr rfl
        intro b hb
        rw [hm b hb]
      rw [hp, mul_assoc]

/-- The finite zero product is entire. -/
theorem entireZeroProduct_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) : Differentiable ℂ (entireZeroProduct f hf S) := by
  exact Differentiable.fun_finsetProd (fun a _ =>
    (differentiable_id.sub_const a).pow (entireMultiplicity f hf a))

/-- A complete compact-set factorization has a quotient nonzero everywhere on that set. -/
theorem entire_compact_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    let S := (entire_finite_zeros_compact hf hne hK).toFinset
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ K, g z ≠ 0) ∧
      ∀ z, f z = entireZeroProduct f hf S z * g z := by
  classical
  dsimp only
  obtain ⟨g, hg, hgS, he⟩ := entire_finite_factor
    (entire_finite_zeros_compact hf hne hK).toFinset hf hne
  refine ⟨g, hg, ?_, he⟩
  intro z hz
  by_cases hfz : f z = 0
  · exact hgS z (by simpa only [Set.Finite.mem_toFinset, mem_setOf_eq] using And.intro hz hfz)
  · intro hgz
    exact hfz (by rw [he z, hgz, mul_zero])

end
end JacobsthalFormal

end


section



/-! A finite Blaschke-product argument gives an explicit Jensen-type bound.
No zero-free boundary is required: only a finite set of inner zeros is removed. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The reflected linear zero factor, normalized on the outer circle. -/
def diskReflectedFactor (c : ℂ) (R : ℝ) (a z : ℂ) : ℂ :=
  ((R:ℂ)^2-conj (a-c)*(z-c))/(R:ℂ)

/-- Reflection preserves the norm of the original zero factor on the outer circle. -/
theorem diskReflectedFactor_norm {c a z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ‖z-c‖ = R) : ‖diskReflectedFactor c R a z‖ = ‖z-a‖ := by
  have he : (R:ℂ)^2-conj (a-c)*(z-c) = (z-c)*conj (z-a) := by
    have hzz : (z-c)*conj (z-c) = (R:ℂ)^2 := by
      simpa only [hz] using Complex.mul_conj' (z-c)
    rw [← hzz, show z-a = (z-c)-(a-c) by ring, map_sub]
    simp only [map_sub]
    ring
  rw [diskReflectedFactor, he, norm_div, norm_mul, RCLike.norm_conj, hz,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_div_cancel_left₀ _ hR.ne'

/-- At the center the reflected factor has norm R. -/
theorem diskReflectedFactor_center {c a : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖diskReflectedFactor c R a c‖ = R := by
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp [diskReflectedFactor, pow_two, hRc, abs_of_pos hR]

/-- A reflected factor is entire in its evaluation variable. -/
theorem diskReflectedFactor_differentiable (c a : ℂ) (R : ℝ) :
    Differentiable ℂ (diskReflectedFactor c R a) := by
  exact ((differentiable_const ((R:ℂ)^2)).sub
    ((differentiable_id.sub_const c).const_mul (conj (a-c)))).div_const (R:ℂ)

/-- Center/outer-circle inequality for any finite collection of full zero factors. -/
theorem entire_finite_zero_product_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (S : Finset ℂ) (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖f c‖ * R^(∑ a ∈ S, entireMultiplicity f hf a) ≤
      M * ∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a := by
  classical
  obtain ⟨g, hg, _, he⟩ := entire_finite_factor S hf hne
  let H : ℂ → ℂ := fun z => g z *
    ∏ a ∈ S, (diskReflectedFactor c R a z)^entireMultiplicity f hf a
  have hH : Differentiable ℂ H := hg.mul (Differentiable.fun_finsetProd
    (fun a _ => (diskReflectedFactor_differentiable c a R).pow _))
  have hnorm : ∀ z ∈ sphere c R, ‖H z‖ = ‖f z‖ := by
    intro z hz
    rw [he z]
    simp only [H, entireZeroProduct, norm_mul, norm_prod, norm_pow]
    have hp : (∏ a ∈ S, ‖diskReflectedFactor c R a z‖^entireMultiplicity f hf a) =
        ∏ a ∈ S, ‖z-a‖^entireMultiplicity f hf a := by
      apply Finset.prod_congr rfl
      intro a _
      rw [diskReflectedFactor_norm hR (mem_sphere_iff_norm.mp hz)]
    rw [hp, mul_comm]
  have hb : ‖H c‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hH.differentiableOn.diffContOnCl
    · rw [frontier_ball c hR.ne']
      intro z hz
      rw [hnorm z hz]
      exact hM z hz
    · rw [closure_ball c hR.ne']
      exact mem_closedBall_self hR.le
  have hcenter : ‖H c‖ = ‖g c‖ * R^(∑ a ∈ S, entireMultiplicity f hf a) := by
    simp only [H, norm_mul, norm_prod, norm_pow, diskReflectedFactor_center hR]
    rw [Finset.prod_pow_eq_pow_sum]
  have hfc : ‖f c‖ = (∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a) * ‖g c‖ := by
    rw [he c]
    simp only [entireZeroProduct, norm_mul, norm_prod, norm_pow]
  rw [hcenter] at hb
  rw [hfc]
  have hp0 : 0 ≤ ∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a :=
    Finset.prod_nonneg (fun a _ => pow_nonneg (norm_nonneg _) _)
  simpa only [mul_assoc, mul_comm M] using mul_le_mul_of_nonneg_left hb hp0

/-- Explicit bound for a finite multiplicity count in a smaller closed disk. -/
theorem entire_disk_zero_count_power {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (c : ℂ) {r R L M : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hL : 0 < L) (hcenter : L ≤ ‖f c‖)
    (hS : ∀ a ∈ S, a ∈ closedBall c r)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    (R/r)^(∑ a ∈ S, entireMultiplicity f hf a) ≤ M/L := by
  have hne : ∃ z, f z ≠ 0 := ⟨c, norm_pos_iff.mp (hL.trans_le hcenter)⟩
  have h := entire_finite_zero_product_bound hf hne S c hR hM
  have hM0 : 0 ≤ M := by
    have hz : c+(R:ℂ) ∈ sphere c R := by
      simp [mem_sphere_iff_norm, abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hz)
  have hp : (∏ a ∈ S, ‖c-a‖^entireMultiplicity f hf a) ≤
      r^(∑ a ∈ S, entireMultiplicity f hf a) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (norm_nonneg _) _)
    intro a ha
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_sub_rev]
    exact mem_closedBall_iff_norm.mp (hS a ha)
  have hfinal : L*R^(∑ a ∈ S, entireMultiplicity f hf a) ≤
      M*r^(∑ a ∈ S, entireMultiplicity f hf a) :=
    (mul_le_mul_of_nonneg_right hcenter (pow_nonneg hR.le _)).trans
      (h.trans (mul_le_mul_of_nonneg_left hp hM0))
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hr _) hL).mpr
  simpa only [mul_comm L] using hfinal

/-- Logarithmic local zero count, with every zero counted by its analytic order. -/
theorem entire_disk_zero_count_log {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (c : ℂ) {r R L M : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hL : 0 < L) (hcenter : L ≤ ‖f c‖)
    (hS : ∀ a ∈ S, a ∈ closedBall c r)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    (∑ a ∈ S, entireMultiplicity f hf a : ℕ)*Real.log (R/r) ≤ Real.log (M/L) := by
  have h := entire_disk_zero_count_power hf S c hr hR hL hcenter hS hM
  have hl := Real.log_le_log (pow_pos (div_pos hR hr) _) h
  simpa only [Real.log_pow] using hl

end
end JacobsthalFormal

end


section


/-! A concrete, unconditional local zero count for the actual zeta function.
Zeros of the entire pole-removed function are counted with analytic multiplicity;
the pole at 1 contributes no zero. Closed disks include their boundary zeros. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric Filter
open scoped BigOperators Topology
noncomputable section

private theorem JacobsthalFormal_ZetaLocalZeroCountV224_zetaPoleRemoved_nontrivial : ∃ c, zetaPoleRemoved c ≠ 0 := by
  exact ⟨1, by simp [zetaPoleRemoved]⟩

/-- Actual zeta zeros, with the pole explicitly excluded. -/
theorem zetaPoleRemoved_zero_iff (a : ℂ) :
    zetaPoleRemoved a = 0 ↔ a ≠ 1 ∧ riemannZeta a = 0 := by
  by_cases ha : a = 1
  · subst a
    simp [zetaPoleRemoved]
  · simp [zetaPoleRemoved, Function.update_of_ne ha, ha,
      mul_eq_zero, sub_ne_zero.mpr ha]

/-- Zeta zeros in every closed disk form a finite set. -/
theorem zetaPoleRemoved_finite_zeros (c : ℂ) (r : ℝ) :
    {a ∈ closedBall c r | zetaPoleRemoved a = 0}.Finite :=
  entire_finite_zeros_compact zetaPoleRemoved_differentiable
    JacobsthalFormal_ZetaLocalZeroCountV224_zetaPoleRemoved_nontrivial (isCompact_closedBall c r)

/-- The canonical multiplicity of a zeta zero, computed from the analytic order of G. -/
def zetaZeroMultiplicity (a : ℂ) : ℕ :=
  entireMultiplicity zetaPoleRemoved zetaPoleRemoved_differentiable a

/-- The exact finite set used by the local count. -/
def zetaDiskZeros (c : ℂ) (r : ℝ) : Finset ℂ :=
  (zetaPoleRemoved_finite_zeros c r).toFinset

/-- The local zero count includes every multiplicity. -/
def zetaDiskZeroCount (c : ℂ) (r : ℝ) : ℕ :=
  ∑ a ∈ zetaDiskZeros c r, zetaZeroMultiplicity a

/-- Membership is equivalent to an actual zero off the pole in the closed disk. -/
theorem mem_zetaDiskZeros (c a : ℂ) (r : ℝ) :
    a ∈ zetaDiskZeros c r ↔ a ∈ closedBall c r ∧ a ≠ 1 ∧ riemannZeta a = 0 := by
  simp only [zetaDiskZeros, Set.Finite.mem_toFinset, mem_setOf_eq,
    zetaPoleRemoved_zero_iff]

/-- Every zero in the count has strictly positive finite multiplicity. -/
theorem zetaZeroMultiplicity_pos_iff (a : ℂ) :
    0 < zetaZeroMultiplicity a ↔ a ≠ 1 ∧ riemannZeta a = 0 := by
  rw [← zetaPoleRemoved_zero_iff]
  exact entireMultiplicity_pos_iff zetaPoleRemoved_differentiable
    JacobsthalFormal_ZetaLocalZeroCountV224_zetaPoleRemoved_nontrivial a

/-- Away from the pole, the same multiplicity is a genuine local analytic
zero factor of zeta itself, not just of the pole-removed function. -/
theorem zetaZeroMultiplicity_local_factor {a : ℂ} (ha : a ≠ 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧ q a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, riemannZeta z = (z-a)^zetaZeroMultiplicity a * q z := by
  obtain ⟨g, hg, hga, he⟩ := entireMultiplicity_global_factor
    zetaPoleRemoved_differentiable JacobsthalFormal_ZetaLocalZeroCountV224_zetaPoleRemoved_nontrivial a
  refine ⟨fun z => g z/(z-1),
    (hg.analyticAt a).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ha),
    div_ne_zero hga (sub_ne_zero.mpr ha), ?_⟩
  have hne : ∀ᶠ z in 𝓝 a, z ≠ 1 := isOpen_ne.mem_nhds ha
  filter_upwards [hne] with z hz
  have h : (z-1)*riemannZeta z = (z-a)^zetaZeroMultiplicity a*g z := by
    simpa only [zetaPoleRemoved, Function.update_of_ne hz, zetaZeroMultiplicity] using he z
  rw [← mul_div_assoc]
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  simpa only [zetaZeroMultiplicity, mul_comm (z-1)] using h

/-- All zeros in a closed disk can be removed, leaving an entire quotient
nonvanishing throughout the disk, including its boundary. -/
theorem zetaDiskZeros_factor (c : ℂ) (r : ℝ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ z, zetaPoleRemoved z =
        (∏ a ∈ zetaDiskZeros c r, (z-a)^zetaZeroMultiplicity a)*g z := by
  exact entire_compact_factor zetaPoleRemoved_differentiable
    JacobsthalFormal_ZetaLocalZeroCountV224_zetaPoleRemoved_nontrivial (isCompact_closedBall c r)

/-- Concrete power bound on zeros in radius 5/4 around 2+it, for every real height. -/
theorem zetaDiskZeroCount_power (t : ℝ) :
    (6/5:ℝ)^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) ≤
      2*(1+3*(|t|+3)*(|t|+4)) := by
  have h := entire_disk_zero_count_power zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) ((2:ℂ)+Complex.I*t)
    (r := 5/4) (R := 3/2) (L := 1/2) (M := 1+3*(|t|+3)*(|t|+4))
    (by norm_num) (by norm_num) (by norm_num) (zetaPoleRemoved_disk_center_lower t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1)
    (fun z hz => zetaPoleRemoved_disk_upper t (sphere_subset_closedBall hz))
  change ((3/2:ℝ)/(5/4))^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) ≤
    (1+3*(|t|+3)*(|t|+4))/(1/2) at h
  norm_num at h
  convert h using 1 <;> ring

/-- The numerical Jensen-type target: N*log(6/5) <= log(2*M(t)). -/
theorem zetaDiskZeroCount_log (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) : ℝ)*Real.log (6/5) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 6/5) _)
    (zetaDiskZeroCount_power t)
  simpa only [Real.log_pow] using h

/-- Equivalent explicit real-valued upper bound for the multiplicity count. -/
theorem zetaDiskZeroCount_le (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4) : ℝ) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) / Real.log (6/5) := by
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 6/5))).mpr
    (zetaDiskZeroCount_log t)

end
end JacobsthalFormal

end


section


/-! Differentiation of finite zero products with multiplicity. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- A product rule retaining the logarithmic coefficient of each factor. -/
theorem finiteProduct_hasDerivAt_coeff {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (l : ι → ℂ) (z : ℂ)
    (h : ∀ a ∈ S, HasDerivAt (f a) (f a z*l a) z) :
    HasDerivAt (fun w => ∏ a ∈ S, f a w) ((∏ a ∈ S, f a z)*(∑ a ∈ S, l a)) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1:ℂ)
  | @insert a S ha ih =>
    have hd := (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
    convert hd using 1
    · funext w
      exact Finset.prod_insert ha
    · rw [Finset.prod_insert ha, Finset.sum_insert ha]
      ring

/-- The logarithmic coefficient of a power counts its multiplicity. -/
theorem hasDerivAt_pow_logCoeff {f : ℂ → ℂ} {z d : ℂ}
    (hf : HasDerivAt f d z) (hz : f z ≠ 0) (n : ℕ) :
    HasDerivAt (fun w => f w^n) (f z^n*((n:ℂ)*d/f z)) z := by
  convert hf.pow n using 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp <;> ring

/-- Exact logarithmic derivative of a finite product of powered analytic factors. -/
theorem finiteProduct_pow_logDerivative {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (m : ι → ℕ) (z : ℂ)
    (hf : ∀ a ∈ S, DifferentiableAt ℂ (f a) z)
    (hn : ∀ a ∈ S, f a z ≠ 0) :
    deriv (fun w => ∏ a ∈ S, f a w^m a) z / (∏ a ∈ S, f a z^m a) =
      ∑ a ∈ S, (m a:ℂ)*deriv (f a) z/f a z := by
  have hp := finiteProduct_hasDerivAt_coeff S (fun a w => f a w^m a)
    (fun a => (m a:ℂ)*deriv (f a) z/f a z) z
    (fun a ha => hasDerivAt_pow_logCoeff (hf a ha).hasDerivAt (hn a ha) (m a))
  rw [hp.deriv]
  exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr
    (fun a ha => pow_ne_zero _ (hn a ha)))

/-- In particular each zero contributes m/(z-a). -/
theorem finiteZeroProduct_logDerivative (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ)
    (hz : ∀ a ∈ S, z ≠ a) :
    deriv (fun w => ∏ a ∈ S, (w-a)^m a) z / (∏ a ∈ S, (z-a)^m a) =
      ∑ a ∈ S, (m a:ℂ)/(z-a) := by
  have h := finiteProduct_pow_logDerivative S (fun a w => w-a) m z
    (fun a _ => differentiableAt_id.sub_const a)
    (fun a ha => sub_ne_zero.mpr (hz a ha))
  simpa only [deriv_sub_const, deriv_id'', mul_one] using h

/-- Logarithmic derivatives add under multiplication of two nonzero factors. -/
theorem logDerivative_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hfn : f z ≠ 0) (hgn : g z ≠ 0) :
    deriv (fun w => f w*g w) z/(f z*g z) =
      deriv f z/f z + deriv g z/g z := by
  change deriv (f * g) z / (f z * g z) = _
  rw [deriv_mul hf hg]
  field_simp <;> ring

/-- A complete finite zero factorization gives an exact partial-fraction identity. -/
theorem logDerivative_of_finite_factor {f g : ℂ → ℂ} (S : Finset ℂ) (m : ℂ → ℕ)
    (hg : Differentiable ℂ g) (he : ∀ w, f w = (∏ a ∈ S, (w-a)^m a)*g w)
    {z : ℂ} (hz : ∀ a ∈ S, z ≠ a) (hgz : g z ≠ 0) :
    deriv f z/f z = (∑ a ∈ S, (m a:ℂ)/(z-a))+deriv g z/g z := by
  have hp : Differentiable ℂ (fun w => ∏ a ∈ S, (w-a)^m a) :=
    Differentiable.fun_finsetProd (fun a _ => (differentiable_id.sub_const a).pow (m a))
  have hpn : (∏ a ∈ S, (z-a)^m a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (hz a ha)))
  rw [show f = (fun w => (∏ a ∈ S, (w-a)^m a)*g w) from funext he]
  rw [logDerivative_mul (hp z) (hg z) hpn hgz, finiteZeroProduct_logDerivative S m z hz]

end
end JacobsthalFormal

end


section


/-! Explicit reflected-factor contributions for the radii 5/4 and 3/2. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The denominator of the correction contributed by a reflected zero. -/
def reflectedZeroDenominator (c a z : ℂ) : ℂ :=
  (3/2:ℂ)^2-conj (a-c)*(z-c)

/-- A reflected zero cannot enter the outer closed disk. -/
theorem reflectedZeroDenominator_lower {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    (3/8:ℝ) ≤ ‖reflectedZeroDenominator c a z‖ := by
  have h := norm_sub_norm_le ((3/2:ℂ)^2) (conj (a-c)*(z-c))
  have hp := mul_le_mul ha hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/4)
  rw [norm_mul, RCLike.norm_conj] at h
  have hn : ‖(3/2:ℂ)^2‖ = (9/4:ℝ) := by norm_num [norm_pow]
  rw [hn] at h
  change (3/8:ℝ) ≤ ‖(3/2:ℂ)^2-conj (a-c)*(z-c)‖
  linarith

/-- The reflected factors are nonzero on the entire outer disk. -/
theorem diskReflectedFactor_ne_zero {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    diskReflectedFactor c (3/2) a z ≠ 0 := by
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  simp only [diskReflectedFactor, hc]
  apply div_ne_zero
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8)
      (reflectedZeroDenominator_lower ha hz))
  · norm_num

/-- Exact derivative of the reflected factor. -/
theorem diskReflectedFactor_hasDeriv (c a z : ℂ) :
    HasDerivAt (diskReflectedFactor c (3/2) a) (-conj (a-c)/(3/2:ℂ)) z := by
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  convert ((hasDerivAt_const z ((3/2:ℂ)^2)).sub
    (((hasDerivAt_id z).sub_const c).const_mul (conj (a-c)))).div_const (3/2:ℂ) using 1
  · funext w
    simp [diskReflectedFactor]
  · ring

/-- The reflected logarithmic derivative is the negative correction term. -/
theorem diskReflectedFactor_logDerivative (c a z : ℂ) :
    deriv (diskReflectedFactor c (3/2) a) z / diskReflectedFactor c (3/2) a z =
      -conj (a-c)/reflectedZeroDenominator c a z := by
  rw [(diskReflectedFactor_hasDeriv c a z).deriv]
  have hc : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by norm_num
  simp only [diskReflectedFactor, reflectedZeroDenominator, hc]
  exact div_div_div_cancel_right₀ (by norm_num : (3/2:ℂ) ≠ 0) _ _

/-- Each reflected correction is uniformly at most 5/4 on the inner unit disk. -/
theorem reflectedZeroCorrection_bound {c a z : ℂ}
    (ha : ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 1) :
    ‖conj (a-c)/reflectedZeroDenominator c a z‖ ≤ 5/4 := by
  have h := norm_sub_norm_le ((3/2:ℂ)^2) (conj (a-c)*(z-c))
  have hp := mul_le_mul ha hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5/4)
  rw [norm_mul, RCLike.norm_conj] at h
  have hn : ‖(3/2:ℂ)^2‖ = (9/4:ℝ) := by norm_num [norm_pow]
  rw [hn] at h
  have hd : (1:ℝ) ≤ ‖reflectedZeroDenominator c a z‖ := by
    change (1:ℝ) ≤ ‖(3/2:ℂ)^2-conj (a-c)*(z-c)‖
    linarith
  rw [norm_div, RCLike.norm_conj]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
  linarith

/-- The complete reflected correction, retaining analytic multiplicities. -/
def reflectedZeroCorrection (S : Finset ℂ) (m : ℂ → ℕ) (c z : ℂ) : ℂ :=
  ∑ a ∈ S, (m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)

/-- The count from Pass 115 controls the entire reflected correction. -/
theorem reflectedZeroCorrection_norm_le (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 1) :
    ‖reflectedZeroCorrection S m c z‖ ≤ (5/4:ℝ)*(∑ a ∈ S, m a : ℕ) := by
  calc
    ‖reflectedZeroCorrection S m c z‖ ≤
        ∑ a ∈ S, ‖(m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (m a:ℝ)*(5/4) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (reflectedZeroCorrection_bound (hS a ha) hz)
        (Nat.cast_nonneg _)
    _ = (5/4:ℝ)*(∑ a ∈ S, m a : ℕ) := by
      rw [← Finset.sum_mul, Nat.cast_sum, mul_comm]

/-- The reflected product contributes exactly minus the finite correction. -/
theorem reflectedProduct_logDerivative (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    deriv (fun w => ∏ a ∈ S, (diskReflectedFactor c (3/2) a w)^m a) z /
        (∏ a ∈ S, (diskReflectedFactor c (3/2) a z)^m a) =
      -reflectedZeroCorrection S m c z := by
  rw [finiteProduct_pow_logDerivative S (diskReflectedFactor c (3/2)) m z
    (fun a _ => (diskReflectedFactor_differentiable c a (3/2)) z)
    (fun a ha => diskReflectedFactor_ne_zero (hS a ha) hz)]
  simp only [reflectedZeroCorrection, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_div_assoc, diskReflectedFactor_logDerivative]
  ring

end
end JacobsthalFormal

end


section


/-! The entire function obtained by reflecting every zero in the radius-5/4 disk.
It is zero-free on that disk and retains the proved outer growth bound. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators
noncomputable section

/-- The entire quotient after removing the complete inner zero set. -/
def zetaZeroQuotient (c : ℂ) : ℂ → ℂ := (zetaDiskZeros_factor c (5/4)).choose

/-- The chosen quotient has the proved complete finite factorization properties. -/
theorem zetaZeroQuotient_spec (c : ℂ) :
    Differentiable ℂ (zetaZeroQuotient c) ∧
    (∀ z ∈ closedBall c (5/4), zetaZeroQuotient c z ≠ 0) ∧
    ∀ z, zetaPoleRemoved z =
      (∏ a ∈ zetaDiskZeros c (5/4), (z-a)^zetaZeroMultiplicity a)*zetaZeroQuotient c z :=
  (zetaDiskZeros_factor c (5/4)).choose_spec

/-- The reflected factors, with the same multiplicities as the original zeros. -/
def zetaReflectedProduct (c z : ℂ) : ℂ :=
  ∏ a ∈ zetaDiskZeros c (5/4),
    (diskReflectedFactor c (3/2) a z)^zetaZeroMultiplicity a

/-- The entire reflected function used for the analytic remainder. -/
def zetaReflectedFunction (c z : ℂ) : ℂ :=
  zetaZeroQuotient c z*zetaReflectedProduct c z

/-- The reflected product is entire. -/
theorem zetaReflectedProduct_differentiable (c : ℂ) :
    Differentiable ℂ (zetaReflectedProduct c) :=
  Differentiable.fun_finsetProd (fun a _ =>
    (diskReflectedFactor_differentiable c a (3/2)).pow (zetaZeroMultiplicity a))

/-- None of the reflected factors vanishes in the outer disk. -/
theorem zetaReflectedProduct_ne_zero {c z : ℂ} (hz : z ∈ closedBall c (3/2)) :
    zetaReflectedProduct c z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact pow_ne_zero _ (diskReflectedFactor_ne_zero
    (mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1)
    (mem_closedBall_iff_norm.mp hz))

/-- Reflection gives an entire function. -/
theorem zetaReflectedFunction_differentiable (c : ℂ) :
    Differentiable ℂ (zetaReflectedFunction c) :=
  (zetaZeroQuotient_spec c).1.mul (zetaReflectedProduct_differentiable c)

/-- All inner zeros have genuinely been removed, including boundary zeros. -/
theorem zetaReflectedFunction_ne_zero {c z : ℂ} (hz : z ∈ closedBall c (5/4)) :
    zetaReflectedFunction c z ≠ 0 := by
  exact mul_ne_zero ((zetaZeroQuotient_spec c).2.1 z hz)
    (zetaReflectedProduct_ne_zero (closedBall_subset_closedBall (by norm_num) hz))

/-- On the outer circle the norm is exactly that of the original G. -/
theorem zetaReflectedFunction_boundary_norm {c z : ℂ} (hz : z ∈ sphere c (3/2)) :
    ‖zetaReflectedFunction c z‖ = ‖zetaPoleRemoved z‖ := by
  rw [(zetaZeroQuotient_spec c).2.2 z]
  simp only [zetaReflectedFunction, zetaReflectedProduct, norm_mul, norm_prod, norm_pow]
  have hp : (∏ a ∈ zetaDiskZeros c (5/4),
      ‖diskReflectedFactor c (3/2) a z‖^zetaZeroMultiplicity a) =
      ∏ a ∈ zetaDiskZeros c (5/4), ‖z-a‖^zetaZeroMultiplicity a := by
    apply Finset.prod_congr rfl
    intro a _
    rw [diskReflectedFactor_norm (by norm_num) (mem_sphere_iff_norm.mp hz)]
  rw [hp, mul_comm]

/-- The center value is not decreased by reflecting inner zeros. -/
theorem zetaReflectedFunction_center_ge (c : ℂ) :
    ‖zetaPoleRemoved c‖ ≤ ‖zetaReflectedFunction c c‖ := by
  rw [(zetaZeroQuotient_spec c).2.2 c]
  simp only [zetaReflectedFunction, zetaReflectedProduct, norm_mul, norm_prod, norm_pow,
    diskReflectedFactor_center (by norm_num : (0:ℝ)<3/2)]
  rw [mul_comm ‖zetaZeroQuotient c c‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (norm_nonneg _) _)
  intro a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_sub_rev]
  exact (mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1).trans
    (by norm_num)

/-- The actual reflected function inherits the explicit growth bound on the full outer disk. -/
theorem zetaReflectedFunction_disk_upper (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤ 1+3*(|t|+3)*(|t|+4) := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (zetaReflectedFunction_differentiable _).differentiableOn.diffContOnCl
  · rw [frontier_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    intro w hw
    rw [zetaReflectedFunction_boundary_norm hw]
    exact zetaPoleRemoved_disk_upper t (sphere_subset_closedBall hw)
  · rwa [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]

/-- Its center lower bound is uniform at every real height. -/
theorem zetaReflectedFunction_center_lower (t : ℝ) :
    (1/2:ℝ) ≤ ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) ((2:ℂ)+Complex.I*t)‖ :=
  (zetaPoleRemoved_disk_center_lower t).trans (zetaReflectedFunction_center_ge _)

end
end JacobsthalFormal

end


section


/-! Exact local zero contributions to the actual zeta logarithmic derivative.
The reflected correction has a logarithmic bound; a quantitative bound on
H'/H remains a separate analytic obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace JacobsthalFormal
open Set Metric Filter
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem JacobsthalFormal_ZetaLocalLogDerivativeV224_local_zero_geometry (c : ℂ) :
    ∀ a ∈ zetaDiskZeros c (5/4), ‖a-c‖ ≤ 5/4 :=
  fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1

/-- The reflected function has the quotient's logarithmic derivative minus
an explicit finite reflected correction. -/
theorem zetaReflectedFunction_logDerivative {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) :
    deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z =
      deriv (zetaZeroQuotient c) z/zetaZeroQuotient c z -
        reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z := by
  have hzR : z ∈ closedBall c (3/2) :=
    closedBall_subset_closedBall (by norm_num) hz
  change deriv (fun w => zetaZeroQuotient c w*zetaReflectedProduct c w) z /
    (zetaZeroQuotient c z*zetaReflectedProduct c z) = _
  rw [logDerivative_mul ((zetaZeroQuotient_spec c).1 z)
    (zetaReflectedProduct_differentiable c z) ((zetaZeroQuotient_spec c).2.1 z hz)
    (zetaReflectedProduct_ne_zero hzR)]
  have h := reflectedProduct_logDerivative (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (JacobsthalFormal_ZetaLocalLogDerivativeV224_local_zero_geometry c) (mem_closedBall_iff_norm.mp hzR)
  change deriv (zetaReflectedProduct c) z/zetaReflectedProduct c z = _ at h
  rw [h, sub_eq_add_neg]

/-- Exact finite zero expansion for G'/G at every nonzero point in the inner disk. -/
theorem zetaPoleRemoved_local_logDerivative {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) (hn : zetaPoleRemoved z ≠ 0) :
    deriv zetaPoleRemoved z/zetaPoleRemoved z =
      (∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(z-a)) +
      deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z +
      reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z := by
  have hza : ∀ a ∈ zetaDiskZeros c (5/4), z ≠ a := by
    intro a ha hza
    subst a
    exact hn ((zetaPoleRemoved_zero_iff z).mpr ((mem_zetaDiskZeros c z (5/4)).mp ha).2)
  have h := logDerivative_of_finite_factor (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (zetaZeroQuotient_spec c).1 (zetaZeroQuotient_spec c).2.2 hza
    ((zetaZeroQuotient_spec c).2.1 z hz)
  rw [h, zetaReflectedFunction_logDerivative hz]
  ring

/-- Pole removal changes the logarithmic derivative by exactly 1/(z-1). -/
theorem zetaPoleRemoved_logDerivative {z : ℂ} (hz : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    deriv zetaPoleRemoved z/zetaPoleRemoved z =
      1/(z-1)+deriv riemannZeta z/riemannZeta z := by
  have he : zetaPoleRemoved =ᶠ[𝓝 z] (fun w => (w-1)*riemannZeta w) := by
    filter_upwards [show ∀ᶠ w in 𝓝 z, w ≠ 1 from isOpen_ne.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  rw [he.deriv_eq, he.eq_of_nhds]
  have h := logDerivative_mul (differentiableAt_id.sub_const 1)
    (differentiableAt_riemannZeta hz) (sub_ne_zero.mpr hz) hn
  simpa only [id_eq, deriv_sub_const, deriv_id''] using h

/-- The analytic term remaining after the pole and all inner zero contributions
are separated from the negative logarithmic derivative. -/
def zetaLocalAnalyticRemainder (c z : ℂ) : ℂ :=
  -deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z -
    reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c z

/-- The actual zeta logarithmic derivative has this exact local expansion. -/
theorem zetaNegativeLogDerivative_local_expansion {c z : ℂ}
    (hz : z ∈ closedBall c (5/4)) (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    zetaNegativeLogDerivative z = 1/(z-1) -
      (∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(z-a)) +
      zetaLocalAnalyticRemainder c z := by
  have hgn : zetaPoleRemoved z ≠ 0 := by
    rw [zetaPoleRemoved, Function.update_of_ne hp]
    exact mul_ne_zero (sub_ne_zero.mpr hp) hn
  have he : zetaNegativeLogDerivative z =
      1/(z-1)-deriv zetaPoleRemoved z/zetaPoleRemoved z := by
    rw [zetaPoleRemoved_logDerivative hp hn]
    unfold zetaNegativeLogDerivative
    ring
  rw [he, zetaPoleRemoved_local_logDerivative hz hgn]
  unfold zetaLocalAnalyticRemainder
  ring

/-- The finite reflected correction is O(log M(t)) with an explicit coefficient. -/
theorem zetaReflectedCorrection_log_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z‖ ≤
      (5/4:ℝ)*(Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) := by
  have h := reflectedZeroCorrection_norm_le
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity
    (JacobsthalFormal_ZetaLocalLogDerivativeV224_local_zero_geometry _) (mem_closedBall_iff_norm.mp hz)
  exact h.trans (mul_le_mul_of_nonneg_left (zetaDiskZeroCount_le t) (by norm_num))

/-- The local remainder is quantitatively reduced to the single zero-free
logarithmic derivative H'/H. No bound on that term is assumed here. -/
theorem zetaLocalAnalyticRemainder_norm_reduction (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
        zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ +
      (5/4:ℝ)*(Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) := by
  have h := norm_sub_le
    (-deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z)
    (reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z)
  simp only [neg_div, norm_neg] at h
  simpa only [zetaLocalAnalyticRemainder, neg_div] using
    h.trans (add_le_add le_rfl (zetaReflectedCorrection_log_bound t hz))

end
end JacobsthalFormal

end


section



/-! A primitive obtained by termwise integration of a convergent analytic series. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

/-- The integrated scalar series, normalized to vanish at its center. -/
def diskSeriesPrimitive (p : FormalMultilinearSeries ℂ ℂ ℂ) (c z : ℂ) : ℂ :=
  ∑' n : ℕ, p.coeff n*(z-c)^(n+1)/(n+1:ℂ)

/-- The normalization is exact even before convergence is used. -/
theorem diskSeriesPrimitive_center (p : FormalMultilinearSeries ℂ ℂ ℂ) (c : ℂ) :
    diskSeriesPrimitive p c c = 0 := by
  simp [diskSeriesPrimitive]

private theorem JacobsthalFormal_DiskPrimitiveV224_integrated_monomial_hasDeriv (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (c z : ℂ) (n : ℕ) :
    HasDerivAt (fun w => p.coeff n*(w-c)^(n+1)/(n+1:ℂ))
      (p.coeff n*(z-c)^n) z := by
  have hn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  convert ((((hasDerivAt_id z).sub_const c).pow (n+1)).const_mul (p.coeff n)).div_const
    (n+1:ℂ) using 1
  · funext w
    rfl
  · simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [hn] <;> ring

/-- Integration of the series is justified on every smaller disk by uniform
summable bounds on the derivatives and convergence at the center. -/
theorem diskSeriesPrimitive_hasDeriv {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {c : ℂ} {R : ℝ≥0}
    (hp : HasFPowerSeriesOnBall f p c R) {z : ℂ} (hz : z ∈ ball c R) :
    HasDerivAt (diskSeriesPrimitive p c) (f z) z := by
  obtain ⟨r, hzr, hrR⟩ := exists_between (mem_ball_iff_norm.mp hz)
  have hr : 0 < r := (norm_nonneg _).trans_lt hzr
  let ρ : ℝ≥0 := ⟨r, hr.le⟩
  have hρR : (ρ:ℝ≥0∞) < R := by exact_mod_cast hrR
  have hsum := p.summable_norm_mul_pow (hρR.trans_le hp.r_le)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n w =>
      p.coeff n*(w-c)^(n+1)/(n+1:ℂ)) (g' := fun n w => p.coeff n*(w-c)^n)
    (t := ball c r) (y₀ := c) hsum isOpen_ball (convex_ball c r).isPreconnected
    (fun n w _ => JacobsthalFormal_DiskPrimitiveV224_integrated_monomial_hasDeriv p c w n)
    (fun n w hw => by
      rw [norm_mul, norm_pow, FormalMultilinearSeries.norm_apply_eq_norm_coef]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hw).le n) (norm_nonneg _))
    (mem_ball_self hr) (by simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℂ))))
    (mem_ball_iff_norm.mpr hzr)
  have he : (∑' n : ℕ, p.coeff n*(z-c)^n) = f z := by
    have hball : z-c ∈ Metric.eball (0:ℂ) R := by
      rw [Metric.eball_coe]
      simpa only [mem_ball_iff_norm, sub_zero] using hz
    have hs := hp.hasSum hball
    simpa only [add_sub_cancel, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul, mul_comm] using hs.tsum_eq
  unfold diskSeriesPrimitive
  simpa only [he] using hd

/-- Every analytic function on a closed disk of positive radius has a normalized
primitive on its interior. -/
theorem exists_normalized_disk_primitive {f : ℂ → ℂ} {c : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ ∀ z ∈ ball c R, HasDerivAt P (f z) z := by
  let p := cauchyPowerSeries f c R
  exact ⟨diskSeriesPrimitive p c, diskSeriesPrimitive_center p c,
    fun z hz => diskSeriesPrimitive_hasDeriv (hf.hasFPowerSeriesOnBall hR) hz⟩

end
end JacobsthalFormal

end


section


/-! A normalized analytic logarithm on a zero-free disk, constructed from
an actual primitive of f'/f rather than a choice of principal arguments. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped Topology NNReal
noncomputable section

/-- A zero-free analytic function on a closed disk admits an analytic logarithm
of f/f(c) on the interior, normalized at c, with derivative f'/f. -/
theorem exists_normalized_disk_log {f : ℂ → ℂ} {c : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ closedBall c R, f z ≠ 0) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ DifferentiableOn ℂ P (ball c R) ∧
      (∀ z ∈ ball c R, HasDerivAt P (deriv f z/f z) z) ∧
      ∀ z ∈ ball c R, Complex.exp (P z) = f z/f c := by
  let k : ℂ → ℂ := fun z => deriv f z/f z
  have hk : AnalyticOnNhd ℂ k (closedBall c R) :=
    fun z hz => (hf.deriv z hz).div (hf z hz) (hn z hz)
  obtain ⟨P, hPc, hPd⟩ := exists_normalized_disk_primitive hR
    (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
  refine ⟨P, hPc, (fun z hz => (hPd z hz).differentiableAt.differentiableWithinAt), hPd, ?_⟩
  let u : ℂ → ℂ := fun z => f z*Complex.exp (-P z)
  have hu : ∀ z ∈ ball c R, HasDerivAt u 0 z := by
    intro z hz
    have hnz := hn z (ball_subset_closedBall hz)
    have hd := ((hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt).mul
      ((Complex.hasDerivAt_exp (-P z)).comp z (hPd z hz).neg)
    convert hd using 1
    · funext w
      rfl
    · change 0 = deriv f z * Complex.exp (-P z) +
        f z * (Complex.exp (-P z) * -(deriv f z / f z))
      field_simp [hnz] <;> ring
  intro z hz
  have hc : c ∈ ball c (R:ℝ) := mem_ball_self (by exact_mod_cast hR)
  have hconst : u z = u c := by
    have h := (convex_ball c (R:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hu w hw).hasDerivWithinAt.hasFDerivWithinAt)
      (C := 0) (fun w _ => by simp) hc hz
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have huc : u c = f c := by simp [u, hPc]
  rw [huc] at hconst
  have he := congrArg (fun x => x*Complex.exp (P z)) hconst
  change (f z*Complex.exp (-P z))*Complex.exp (P z) = f c*Complex.exp (P z) at he
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at he
  exact (eq_div_iff (hn c (mem_closedBall_self R.coe_nonneg))).mpr
    (by simpa only [mul_comm] using he.symm)

/-- The real part of any such logarithm is exactly the logarithm of the norm ratio. -/
theorem normalized_disk_log_re {f P : ℂ → ℂ} {c z : ℂ}
    (he : Complex.exp (P z) = f z/f c) :
    (P z).re = Real.log (‖f z‖/‖f c‖) := by
  have h := congrArg norm he
  rw [show ‖Complex.exp (P z)‖ = Real.exp (P z).re from Complex.norm_exp _, norm_div] at h
  have hlog := congrArg Real.log h
  simpa only [Real.log_exp] using hlog

/-- A norm upper bound and a positive center lower bound control the real part
of the normalized logarithm, on its entire domain of construction. -/
theorem normalized_disk_log_re_le {f P : ℂ → ℂ} {c z : ℂ} {L M : ℝ}
    (hL : 0 < L) (hc : L ≤ ‖f c‖) (hz : ‖f z‖ ≤ M)
    (hn : f z ≠ 0) (he : Complex.exp (P z) = f z/f c) :
    (P z).re ≤ Real.log (M/L) := by
  rw [normalized_disk_log_re he]
  apply Real.log_le_log (div_pos (norm_pos_iff.mpr hn) (hL.trans_le hc))
  exact div_le_div₀ ((norm_nonneg _).trans hz) hz hL hc

end
end JacobsthalFormal

end


section




/-! An explicit derivative estimate from a one-sided real-part bound.
The radii match the local zero-removal construction. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped Topology
noncomputable section

/-- The elementary half-plane to disk transform is strictly inside the unit disk. -/
theorem halfPlaneTransform_norm_lt {u : ℂ} {A : ℝ} (hA : 0 < A) (hu : u.re < A) :
    ‖u/((2*A:ℝ)-u)‖ < 1 := by
  have he : ‖((2*A:ℝ):ℂ)-u‖^2-‖u‖^2 = 4*A*(A-u.re) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpos : 0 < 4*A*(A-u.re) := mul_pos (by positivity) (sub_pos.mpr hu)
  have hlt : ‖u‖ < ‖((2*A:ℝ):ℂ)-u‖ := by
    nlinarith [norm_nonneg u, norm_nonneg (((2*A:ℝ):ℂ)-u)]
  rw [norm_div]
  exact (div_lt_one ((norm_nonneg u).trans_lt hlt)).mpr hlt

private theorem JacobsthalFormal_DiskCaratheodoryV224_halfPlaneTransform_den_ne {u : ℂ} {A : ℝ}
    (hA : 0 < A) (hu : u.re < A) : ((2*A:ℝ):ℂ)-u ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
  linarith

/-- Schwarz's lemma gives the needed interior norm bound for a normalized
analytic function whose real part is bounded above. -/
theorem disk_realPart_norm_bound {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c (9/8)) : ‖P z‖ ≤ 18*A := by
  let q : ℂ → ℂ := fun w => P w/((2*A:ℝ)-P w)
  have hden : ∀ w ∈ ball c (5/4), ((2*A:ℝ):ℂ)-P w ≠ 0 :=
    fun w hw => JacobsthalFormal_DiskCaratheodoryV224_halfPlaneTransform_den_ne hA (hRe w hw)
  have hq : DifferentiableOn ℂ q (ball c (5/4)) :=
    hP.div ((differentiableOn_const _).sub hP) hden
  have hqc : q c = 0 := by simp [q, hPc]
  have hmap : MapsTo q (ball c (5/4)) (ball (q c) 1) := by
    intro w hw
    rw [hqc, mem_ball_zero_iff]
    exact halfPlaneTransform_norm_lt hA (hRe w hw)
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq
    (fun _ hw => ball_subset_closedBall (hmap hw)) hzin
  rw [hqc, dist_zero_right, dist_eq_norm] at hsch
  have hq9 : ‖q z‖ ≤ 9/10 := by
    have hzr := mem_closedBall_iff_norm.mp hz
    norm_num only [show (1:ℝ)/(5/4)=4/5 by norm_num] at hsch
    linarith
  have he : P z = q z*(((2*A:ℝ):ℂ)-P z) :=
    (div_mul_cancel₀ (P z) (hden z hzin)).symm
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have hconstant : ‖((2*A:ℝ):ℂ)‖ = 2*A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb : ‖((2*A:ℝ):ℂ)-P z‖ ≤ 2*A+‖P z‖ := by
    simpa only [hconstant] using norm_sub_le (((2*A:ℝ):ℂ)) (P z)
  have h1 := mul_le_mul_of_nonneg_left hb (norm_nonneg (q z))
  have h2 := mul_le_mul_of_nonneg_right hq9 (show 0 ≤ 2*A+‖P z‖ by positivity)
  nlinarith

private theorem JacobsthalFormal_DiskCaratheodoryV224_disk_shift_geometry {c z w : ℂ} (hz : z ∈ closedBall c 1)
    (hw : w ∈ closedBall z (1/8)) : w ∈ closedBall c (9/8) := by
  have ht := norm_add_le (w-z) (z-c)
  rw [sub_add_sub_cancel] at ht
  have h1 := mem_closedBall_iff_norm.mp hz
  have h2 := mem_closedBall_iff_norm.mp hw
  apply mem_closedBall_iff_norm.mpr
  linarith

/-- A Cauchy derivative estimate makes the real-part bound quantitative on the unit disk. -/
theorem disk_realPart_deriv_bound {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c 1) : ‖deriv P z‖ ≤ 144*A := by
  have hd : DiffContOnCl ℂ P (ball z (1/8)) := by
    apply DifferentiableOn.diffContOnCl
    apply hP.mono
    rw [closure_ball z (by norm_num : (1/8:ℝ) ≠ 0)]
    intro w hw
    exact closedBall_subset_ball (by norm_num) (JacobsthalFormal_DiskCaratheodoryV224_disk_shift_geometry hz hw)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/8) hd (C := 18*A)
    (fun w hw => disk_realPart_norm_bound hA hP hPc hRe
      (JacobsthalFormal_DiskCaratheodoryV224_disk_shift_geometry hz (sphere_subset_closedBall hw)))
  convert h using 1 <;> ring

end
end JacobsthalFormal

end


section


/-! A quantitative local zero expansion for the actual zeta function.
All analytic estimates here are derived from the reflected entire function,
its disk bounds, and the normalized logarithm construction. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators Topology NNReal
noncomputable section

/-- The actual reflected zeta function admits a normalized logarithm on the
zero-removal disk, with its actual logarithmic derivative. -/
theorem zetaReflectedFunction_exists_log (c : ℂ) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ DifferentiableOn ℂ P (ball c (5/4)) ∧
      (∀ z ∈ ball c (5/4), HasDerivAt P
        (deriv (zetaReflectedFunction c) z/zetaReflectedFunction c z) z) ∧
      ∀ z ∈ ball c (5/4), Complex.exp (P z) =
        zetaReflectedFunction c z/zetaReflectedFunction c c := by
  exact exists_normalized_disk_log (R := (5/4:ℝ≥0)) (by norm_num)
    (fun z _ => (zetaReflectedFunction_differentiable c).analyticAt z)
    (fun _ hz => zetaReflectedFunction_ne_zero hz)

/-- The logarithmic scale used in the local bounds is strictly positive at every height. -/
theorem zetaLocalLogScale_pos (t : ℝ) :
    0 < Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_pos
  have hp : 0 ≤ 3*(|t|+3)*(|t|+4) := by positivity
  linarith

/-- The missing zero-free logarithmic derivative term has an explicit logarithmic bound. -/
theorem zetaReflectedFunction_logDerivative_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      288*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := Real.log (2*(1+3*(|t|+3)*(|t|+4)))
  have hB : 0 < B := zetaLocalLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re < 2*B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) :=
      closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by norm_num : (0:ℝ)<1/2)
      (zetaReflectedFunction_center_lower t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    have heq : (1+3*(|t|+3)*(|t|+4))/(1/2:ℝ) =
        2*(1+3*(|t|+3)*(|t|+4)) := by ring
    rw [heq] at h
    change (P w).re ≤ B at h
    linarith
  have hbound := disk_realPart_deriv_bound (by positivity : 0 < 2*B) hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hbound
  change _ ≤ 288*B
  nlinarith

/-- The complete analytic remainder is logarithmically bounded on the unit disk.
The coefficient is explicit; no quantitative zero-free strip is a hypothesis. -/
theorem zetaLocalAnalyticRemainder_log_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := (zetaLocalAnalyticRemainder_norm_reduction t hz).trans
    (add_le_add (zetaReflectedFunction_logDerivative_bound t hz) le_rfl)
  convert h using 1 <;> ring

/-- An explicit error estimate for the actual local zero expansion of -zeta'/zeta. -/
theorem zetaNegativeLogDerivative_local_error_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    ‖zetaNegativeLogDerivative z - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a))‖ ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  rw [zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp hn, add_sub_cancel_left]
  exact zetaLocalAnalyticRemainder_log_bound t hz

/-- The real part of the expansion has a two-sided explicit error bound. -/
theorem zetaNegativeLogDerivative_local_real_error_bound (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    |(zetaNegativeLogDerivative z).re - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a)).re| ≤
      (288+(5/4:ℝ)/Real.log (6/5))*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := zetaNegativeLogDerivative_local_error_bound t hz hp hn
  exact (Complex.abs_re_le_norm _).trans h

end
end JacobsthalFormal

end


section



/-! Signed zero contributions and real-part upper bounds for the actual
negative logarithmic derivative in the right half-plane. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators
noncomputable section

def zetaLocalRemainderCoefficient : ℝ := 288+(5/4:ℝ)/Real.log (6/5)

/-- An actual zeta zero cannot lie to the right of one. -/
theorem zetaZero_re_le_one {a : ℂ} (ha : riemannZeta a = 0) : a.re ≤ 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_lt_re (lt_of_not_ge h) ha

/-- Every local zero term has nonnegative real part at Re(s)>1. -/
theorem zetaLocalZeroTerm_re_nonneg {c s a : ℂ} {r : ℝ}
    (hs : 1 < s.re) (ha : a ∈ zetaDiskZeros c r) :
    0 ≤ ((zetaZeroMultiplicity a:ℂ)/(s-a)).re := by
  have har := zetaZero_re_le_one ((mem_zetaDiskZeros c a r).mp ha).2.2
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
    zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (Complex.normSq_nonneg _)

/-- At height t, the point sigma+it is in the unit disk about 2+it
whenever 1<=sigma<=2. -/
theorem zetaVerticalPoint_mem_unit {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (σ:ℂ)+Complex.I*t ∈ closedBall ((2:ℂ)+Complex.I*t) 1 := by
  rw [mem_closedBall_iff_norm]
  have he : ((σ:ℂ)+Complex.I*t)-((2:ℂ)+Complex.I*t) = ((σ-2:ℝ):ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- Dropping the nonnegative zero contributions gives an unconditional
real-part upper bound for the actual logarithmic derivative. -/
theorem zetaNegativeLogDerivative_local_re_upper {σ : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re +
      zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let s : ℂ := (σ:ℂ)+Complex.I*t
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hs : 1 < s.re := by simpa [s] using hσ
  have hp : s ≠ 1 := by intro h; simpa [h] using hs
  have hz := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm (zetaLocalAnalyticRemainder c s)).trans
    (zetaLocalAnalyticRemainder_log_bound t hz)
  have hsum : 0 ≤ (∑ a ∈ zetaDiskZeros c (5/4),
      (zetaZeroMultiplicity a:ℂ)/(s-a)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun a ha => zetaLocalZeroTerm_re_nonneg hs ha)
  change (zetaNegativeLogDerivative s).re ≤ _
  rw [he, Complex.add_re, Complex.sub_re]
  change _ ≤ _+zetaLocalRemainderCoefficient*_
  change _ ≤ zetaLocalRemainderCoefficient*_ at hE
  linarith

/-- A zero at beta+it in the inner disk contributes at least 1/(sigma-beta).
Its actual analytic multiplicity is retained before this lower estimate. -/
theorem zetaLocalZeroSum_re_lower {σ β t : ℝ}
    (hσ : 1 < σ) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    1/(σ-β) ≤ (∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
      (zetaZeroMultiplicity a:ℂ)/(((σ:ℂ)+Complex.I*t)-a)).re := by
  let a : ℂ := (β:ℂ)+Complex.I*t
  let s : ℂ := (σ:ℂ)+Complex.I*t
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hβ1 : β ≤ 1 := by simpa [a] using zetaZero_re_le_one hz
  have hmem : a ∈ zetaDiskZeros c (5/4) := by
    apply (mem_zetaDiskZeros c a (5/4)).mpr
    refine ⟨?_, ha, hz⟩
    rw [mem_closedBall_iff_norm]
    have he : a-c = ((β-2:ℝ):ℂ) := by dsimp [a,c]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hm : (1:ℝ) ≤ zetaZeroMultiplicity a := by
    exact_mod_cast (zetaZeroMultiplicity_pos_iff a).mpr ⟨ha,hz⟩
  have hterm : ((zetaZeroMultiplicity a:ℂ)/(s-a)).re =
      (zetaZeroMultiplicity a:ℝ)/(σ-β) := by
    have he : s-a = ((σ-β:ℝ):ℂ) := by dsimp [s,a]; push_cast; ring
    rw [he]
    norm_cast
  rw [Complex.re_sum]
  calc
    1/(σ-β) ≤ (zetaZeroMultiplicity a:ℝ)/(σ-β) :=
      div_le_div_of_nonneg_right hm (by linarith)
    _ = ((zetaZeroMultiplicity a:ℂ)/(s-a)).re := hterm.symm
    _ ≤ ∑ b ∈ zetaDiskZeros c (5/4), ((zetaZeroMultiplicity b:ℂ)/(s-b)).re :=
      Finset.single_le_sum (fun b hb => zetaLocalZeroTerm_re_nonneg
        (by simpa [s] using hσ) hb) hmem

/-- Keeping a specific zero in the sum gives the negative term needed for exclusion. -/
theorem zetaNegativeLogDerivative_local_re_upper_of_zero {σ β t : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) +
      zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have hs : 1 < ((σ:ℂ)+Complex.I*t).re := by simpa using hσ
  have hp : (σ:ℂ)+Complex.I*t ≠ 1 := by intro h; simpa [h] using hs
  have hmem := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hmem) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm _).trans (zetaLocalAnalyticRemainder_log_bound t hmem)
  have hsum := zetaLocalZeroSum_re_lower hσ hβ ha hz
  rw [he, Complex.add_re, Complex.sub_re]
  change _ ≤ zetaLocalRemainderCoefficient*_ at hE
  linarith

/-- Away from height zero, a uniform pole bound is enough for a first explicit strip. -/
theorem zetaPoleTerm_re_le_eight {s : ℂ} (ht : (1/8:ℝ) ≤ |s.im|) :
    (1/(s-1)).re ≤ 8 := by
  have hnorm : (1/8:ℝ) ≤ ‖s-1‖ :=
    ht.trans (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      Complex.abs_im_le_norm (s-1))
  calc
    (1/(s-1)).re ≤ ‖1/(s-1)‖ := Complex.re_le_norm _
    _ = 1/‖s-1‖ := by rw [norm_div, norm_one]
    _ ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)

end
end JacobsthalFormal

end


section


/-! A positive explicit logarithmic height scale for the zero-free strip. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaLocalErrorBudget (t : ℝ) : ℝ :=
  1+zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4)))

theorem zetaLocalRemainderCoefficient_pos : 0 < zetaLocalRemainderCoefficient := by
  have h : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaLocalRemainderCoefficient
  positivity

/-- The error budget is at least one at every real height. -/
theorem zetaLocalErrorBudget_ge_one (t : ℝ) : 1 ≤ zetaLocalErrorBudget t := by
  have h := mul_pos zetaLocalRemainderCoefficient_pos (zetaLocalLogScale_pos t)
  unfold zetaLocalErrorBudget
  linarith

/-- The height-zero budget is no larger than any other height's budget. -/
theorem zetaLocalErrorBudget_zero_le (t : ℝ) :
    zetaLocalErrorBudget 0 ≤ zetaLocalErrorBudget t := by
  have h := Real.log_le_log (by norm_num :
      (0:ℝ)<2*(1+3*(|0|+3)*(|0|+4)))
    (show 2*(1+3*(|0|+3)*(|0|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by
      norm_num
      nlinarith [abs_nonneg t, sq_nonneg |t|])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    zetaLocalRemainderCoefficient_pos.le)

/-- Doubling the height costs at most a factor two in this logarithmic budget. -/
theorem zetaLocalErrorBudget_double_le (t : ℝ) :
    zetaLocalErrorBudget (2*t) ≤ 2*zetaLocalErrorBudget t := by
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hpoly : 1+3*(|2*t|+3)*(|2*t|+4) ≤ 4*m := by
    rw [abs_mul]
    norm_num
    dsimp [m]
    nlinarith [abs_nonneg t]
  have hlarge : 2*(1+3*(|2*t|+3)*(|2*t|+4)) ≤ (2*m)^2 := by
    nlinarith
  have hlog := Real.log_le_log (by positivity :
      (0:ℝ)<2*(1+3*(|2*t|+3)*(|2*t|+4))) hlarge
  rw [Real.log_pow] at hlog
  have h := mul_le_mul_of_nonneg_left hlog zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget
  dsimp [m] at h
  nlinarith

/-- A convenient enlargement of the already proved local real-part bound. -/
theorem zetaNegativeLogDerivative_re_budget {σ : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re + zetaLocalErrorBudget t := by
  have h := zetaNegativeLogDerivative_local_re_upper hσ hσ2 t
  unfold zetaLocalErrorBudget
  linarith

/-- The error budget also applies when a specific nearby zero is retained. -/
theorem zetaNegativeLogDerivative_re_budget_of_zero {σ β t : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) + zetaLocalErrorBudget t := by
  have h := zetaNegativeLogDerivative_local_re_upper_of_zero hσ hσ2 hβ ha hz
  unfold zetaLocalErrorBudget
  linarith

end
end JacobsthalFormal

end


section


/-! An explicit zero-free strip for the actual zeta function at every height.
The constants are deliberately coarse; every analytic input is proved. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaZeroFreeWidth (t : ℝ) : ℝ := 1/(1000*zetaLocalErrorBudget t)

theorem zetaZeroFreeWidth_pos (t : ℝ) : 0 < zetaZeroFreeWidth t := by
  have h : 0 < zetaLocalErrorBudget t := lt_of_lt_of_le zero_lt_one
    (zetaLocalErrorBudget_ge_one t)
  unfold zetaZeroFreeWidth
  positivity

theorem zetaZeroFreeWidth_le (t : ℝ) : zetaZeroFreeWidth t ≤ 1/1000 := by
  have h := zetaLocalErrorBudget_ge_one t
  unfold zetaZeroFreeWidth
  apply (div_le_iff₀ (by linarith : 0 < 1000*zetaLocalErrorBudget t)).mpr
  linarith

/-- The 3,4,1 positivity inequality excludes every zero in the stated strip
at heights at least 1/8 in absolute value. -/
theorem zeta_ne_zero_explicit_strip_high {β t : ℝ}
    (ht : (1/8:ℝ) ≤ |t|) (hstrip : 1-zetaZeroFreeWidth t ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) : riemannZeta ((β:ℂ)+Complex.I*t) ≠ 0 := by
  intro hz
  let A : ℝ := zetaLocalErrorBudget t
  have hA : 1 ≤ A := zetaLocalErrorBudget_ge_one t
  have hApos : 0 < A := by linarith
  let d : ℝ := 1/(100*A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdle : d ≤ 1/100 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity : 0 < 100*A)).mpr
    linarith
  have hdmul : d*(100*A) = 1 := div_mul_cancel₀ _ (by positivity)
  have hwidth : zetaZeroFreeWidth t = d/10 := by
    dsimp [zetaZeroFreeWidth,d,A]
    ring
  have hβ1 : β ≤ 1 := by simpa using zetaZero_re_le_one hz
  have hβ34 : 3/4 ≤ β := by
    have hw := zetaZeroFreeWidth_le t
    linarith
  have hσ : 1 < 1+d := by linarith
  have hσ2 : 1+d ≤ 2 := by linarith
  have hzero := zetaNegativeLogDerivative_re_budget hσ hσ2 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hzero
  have hp0 : (1/(((1+d:ℝ):ℂ)-1)).re = 1/d := by
    have he : ((1+d:ℝ):ℂ)-1 = (d:ℂ) := by push_cast; ring
    rw [he]
    norm_cast
  rw [hp0] at hzero
  have hA0 : zetaLocalErrorBudget 0 ≤ A := zetaLocalErrorBudget_zero_le t
  have hA2 : zetaLocalErrorBudget (2*t) ≤ 2*A := zetaLocalErrorBudget_double_le t
  have hone := zetaNegativeLogDerivative_re_budget_of_zero hσ hσ2 hβ34 ha hz
  have htwo := zetaNegativeLogDerivative_re_budget hσ hσ2 (2*t)
  have hp1 := zetaPoleTerm_re_le_eight
    (s := ((1+d:ℝ):ℂ)+Complex.I*t) (by simpa using ht)
  have ht2 : (1/8:ℝ) ≤ |2*t| := by rw [abs_mul]; norm_num; linarith
  have hp2 := zetaPoleTerm_re_le_eight
    (s := ((1+d:ℝ):ℂ)+Complex.I*(2*t)) (by simpa using ht2)
  have hpos := zetaNegativeLogDerivative_three_four_one hσ t
  push_cast at hzero hone htwo hp1 hp2 hpos
  have hcombined : 0 ≤ 3*(1/d) - 4*(1/(1+d-β)) + 40 + 9*A := by
    change _ ≤ _-1/(1+d-β)+A at hone
    linarith only [hzero, hA0, hone, htwo, hp1, hp2, hpos, hA2]
  have hden : 0 < 1+d-β := by linarith
  have hclose : 1+d-β ≤ 11*d/10 := by rw [hwidth] at hstrip; linarith
  have hrec : 1000*A/11 ≤ 1/(1+d-β) := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hclose
      (by positivity : 0 ≤ 1000*A/11)
    nlinarith only [hm, hdmul]
  have hinv : 1/d = 100*A := (div_eq_iff (ne_of_gt hd)).mpr (by nlinarith [hdmul])
  rw [hinv] at hcombined
  linarith only [hA, hcombined, hrec]

/-- At every real height, zeta is nonzero on and to the right of the explicit
logarithmic boundary. The original pole is excluded from the statement. -/
theorem zeta_ne_zero_explicit_strip {s : ℂ} (hs : s ≠ 1)
    (hstrip : 1-zetaZeroFreeWidth s.im ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hr : 1 < s.re
  · exact riemannZeta_ne_zero_of_one_lt_re hr
  have hre : s.re ≤ 1 := le_of_not_gt hr
  by_cases ht : (1/8:ℝ) ≤ |s.im|
  · have he : (s.re:ℂ)+Complex.I*s.im = s := by apply Complex.ext <;> simp
    have h := zeta_ne_zero_explicit_strip_high ht hstrip (by simpa only [he] using hs)
    simpa only [he] using h
  · apply zeta_ne_zero_near_one _ hs
    have h := Complex.norm_le_abs_re_add_abs_im (s-1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero, abs_of_nonpos (sub_nonpos.mpr hre)] at h
    have hw := zetaZeroFreeWidth_le s.im
    change ‖s-1‖ ≤ _ at h
    linarith

/-- Every actual zero off the pole lies strictly left of the explicit boundary. -/
theorem zetaZero_re_lt_strip_boundary {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s = 0) :
    s.re < 1-zetaZeroFreeWidth s.im := by
  exact lt_of_not_ge (fun h => zeta_ne_zero_explicit_strip hs h hz)

/-- The entire pole-removed zeta function has no zeros in this closed strip,
including the point s=1 itself. -/
theorem zetaPoleRemoved_ne_zero_explicit_strip {s : ℂ}
    (hstrip : 1-zetaZeroFreeWidth s.im ≤ s.re) : zetaPoleRemoved s ≠ 0 := by
  intro h
  have hz := (zetaPoleRemoved_zero_iff s).mp h
  exact zeta_ne_zero_explicit_strip hz.1 hstrip hz.2

end
end JacobsthalFormal

end


section

set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped Topology
noncomputable section

private theorem JacobsthalFormal_DiskDerivativeExtendedV224_halfPlaneTransform_den_ne {u : ℂ} {A : ℝ}
    (hA : 0 < A) (hu : u.re < A) : ((2*A:ℝ):ℂ)-u ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
  linarith

/-- Schwarz's lemma gives the needed interior extended norm bound for a normalized
analytic function whose real part is bounded above. -/
theorem disk_realPart_norm_bound_extended {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c (19/16)) : ‖P z‖ ≤ 38*A := by
  let q : ℂ → ℂ := fun w => P w/((2*A:ℝ)-P w)
  have hden : ∀ w ∈ ball c (5/4), ((2*A:ℝ):ℂ)-P w ≠ 0 :=
    fun w hw => JacobsthalFormal_DiskDerivativeExtendedV224_halfPlaneTransform_den_ne hA (hRe w hw)
  have hq : DifferentiableOn ℂ q (ball c (5/4)) :=
    hP.div ((differentiableOn_const _).sub hP) hden
  have hqc : q c = 0 := by simp [q, hPc]
  have hmap : MapsTo q (ball c (5/4)) (ball (q c) 1) := by
    intro w hw
    rw [hqc, mem_ball_zero_iff]
    exact halfPlaneTransform_norm_lt hA (hRe w hw)
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq
    (fun _ hw => ball_subset_closedBall (hmap hw)) hzin
  rw [hqc, dist_zero_right, dist_eq_norm] at hsch
  have hq9 : ‖q z‖ ≤ 19/20 := by
    have hzr := mem_closedBall_iff_norm.mp hz
    norm_num only [show (1:ℝ)/(5/4)=4/5 by norm_num] at hsch
    linarith
  have he : P z = q z*(((2*A:ℝ):ℂ)-P z) :=
    (div_mul_cancel₀ (P z) (hden z hzin)).symm
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have hconstant : ‖((2*A:ℝ):ℂ)‖ = 2*A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb : ‖((2*A:ℝ):ℂ)-P z‖ ≤ 2*A+‖P z‖ := by
    simpa only [hconstant] using norm_sub_le (((2*A:ℝ):ℂ)) (P z)
  have h1 := mul_le_mul_of_nonneg_left hb (norm_nonneg (q z))
  have h2 := mul_le_mul_of_nonneg_right hq9 (show 0 ≤ 2*A+‖P z‖ by positivity)
  nlinarith

private theorem JacobsthalFormal_DiskDerivativeExtendedV224_disk_shift_geometry_extended {c z w : ℂ} (hz : z ∈ closedBall c (9/8))
    (hw : w ∈ closedBall z (1/16)) : w ∈ closedBall c (19/16) := by
  have ht := norm_add_le (w-z) (z-c)
  rw [sub_add_sub_cancel] at ht
  have h1 := mem_closedBall_iff_norm.mp hz
  have h2 := mem_closedBall_iff_norm.mp hw
  apply mem_closedBall_iff_norm.mpr
  linarith

/-- A Cauchy derivative estimate makes the real-part bound quantitative on the radius-9/8 disk. -/
theorem disk_realPart_deriv_bound_extended {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c (9/8)) : ‖deriv P z‖ ≤ 608*A := by
  have hd : DiffContOnCl ℂ P (ball z (1/16)) := by
    apply DifferentiableOn.diffContOnCl
    apply hP.mono
    rw [closure_ball z (by norm_num : (1/16:ℝ) ≠ 0)]
    intro w hw
    exact closedBall_subset_ball (by norm_num) (JacobsthalFormal_DiskDerivativeExtendedV224_disk_shift_geometry_extended hz hw)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/16) hd (C := 38*A)
    (fun w hw => disk_realPart_norm_bound_extended hA hP hPc hRe
      (JacobsthalFormal_DiskDerivativeExtendedV224_disk_shift_geometry_extended hz (sphere_subset_closedBall hw)))
  convert h using 1 <;> ring

end
end JacobsthalFormal

end


section

set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
noncomputable section

theorem zetaReflectedFunction_logDerivative_bound_extended (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/8)) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      1216*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := Real.log (2*(1+3*(|t|+3)*(|t|+4)))
  have hB : 0 < B := zetaLocalLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re < 2*B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) :=
      closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by norm_num : (0:ℝ)<1/2)
      (zetaReflectedFunction_center_lower t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    have heq : (1+3*(|t|+3)*(|t|+4))/(1/2:ℝ) =
        2*(1+3*(|t|+3)*(|t|+4)) := by ring
    rw [heq] at h
    change (P w).re ≤ B at h
    linarith
  have hbound := disk_realPart_deriv_bound_extended (by positivity : 0 < 2*B) hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hbound
  change _ ≤ 1216*B
  nlinarith


end
end JacobsthalFormal

end


section

set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
noncomputable section

/-- Nearby heights have comparable explicit error budgets. -/
theorem zetaLocalErrorBudget_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaLocalErrorBudget u ≤ 2*zetaLocalErrorBudget t := by
  have hu : |u| ≤ |t|+2 := by
    have h := abs_add_le (u-t) t
    rw [sub_add_cancel] at h
    linarith
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hu2 : |u|^2 ≤ (|t|+2)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hp : 1+3*(|u|+3)*(|u|+4) ≤ 4*m := by
    dsimp [m]
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hlarge : 2*(1+3*(|u|+3)*(|u|+4)) ≤ (2*m)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2*(1+3*(|u|+3)*(|u|+4))) hlarge
  rw [Real.log_pow] at hl
  have h := mul_le_mul_of_nonneg_left hl zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget
  dsimp [m] at h
  nlinarith

/-- Width at a nearby height is at least half the width at the reference height. -/
theorem zetaZeroFreeWidth_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaZeroFreeWidth t/2 ≤ zetaZeroFreeWidth u := by
  have hu : 0 < zetaLocalErrorBudget u := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one u)
  have ht : 0 < zetaLocalErrorBudget t := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one t)
  have h := zetaLocalErrorBudget_nearby hut
  unfold zetaZeroFreeWidth
  have he : (1/(1000*zetaLocalErrorBudget t))/2 = 1/(2000*zetaLocalErrorBudget t) := by ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Every zero in the local expansion is separated from the inner quarter-strip. -/
theorem zetaLocalZero_separation {s a : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re)
    (ha : a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4)) :
    zetaZeroFreeWidth s.im/4 ≤ ‖s-a‖ := by
  have hmem := (mem_zetaDiskZeros _ a _).mp ha
  have him : |a.im-s.im| ≤ 2 := by
    have h := (Complex.abs_im_le_norm (a-((2:ℂ)+Complex.I*s.im))).trans
      (mem_closedBall_iff_norm.mp hmem.1)
    simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at h
    linarith
  have hw := zetaZeroFreeWidth_nearby him
  have hz := zetaZero_re_lt_strip_boundary hmem.2.1 hmem.2.2
  have hr := Complex.re_le_norm (s-a)
  simp only [Complex.sub_re] at hr
  change s.re-a.re ≤ ‖s-a‖ at hr
  linarith

/-- Points in the quarter-strip up to real part 2 lie in the enlarged local disk. -/
theorem zetaQuarterStrip_mem_extended {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    s ∈ closedBall ((2:ℂ)+Complex.I*s.im) (9/8) := by
  have hw := zetaZeroFreeWidth_le s.im
  have he : s-((2:ℂ)+Complex.I*s.im) = ((s.re-2:ℝ):ℂ) := by
    apply Complex.ext <;> simp
  rw [mem_closedBall_iff_norm, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  linarith

end
end JacobsthalFormal

end


section

set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- A uniform bound for the complete reflected correction on the outer disk. -/
theorem reflectedZeroCorrection_outer_bound (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    ‖reflectedZeroCorrection S m c z‖ ≤ 4*(∑ a ∈ S, m a : ℕ) := by
  have hterm : ∀ a ∈ S, ‖conj (a-c)/reflectedZeroDenominator c a z‖ ≤ 4 := by
    intro a ha
    have hd := reflectedZeroDenominator_lower (hS a ha) hz
    rw [norm_div, RCLike.norm_conj]
    apply (div_le_iff₀ (by linarith : 0 < ‖reflectedZeroDenominator c a z‖)).mpr
    linarith [hS a ha]
  calc
    ‖reflectedZeroCorrection S m c z‖ ≤ ∑ a ∈ S,
        ‖(m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (m a:ℝ)*4 := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (Nat.cast_nonneg _)
    _ = 4*(∑ a ∈ S, m a : ℕ) := by rw [← Finset.sum_mul, Nat.cast_sum, mul_comm]

/-- Explicit inverse distance to every zero in the local expansion. -/
theorem zetaLocalZero_reciprocal_bound {s a : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re)
    (ha : a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4)) :
    ‖1/(s-a)‖ ≤ 4000*zetaLocalErrorBudget s.im := by
  have hw := zetaZeroFreeWidth_pos s.im
  have hsep := zetaLocalZero_separation hs ha
  rw [norm_div, norm_one]
  have h := one_div_le_one_div_of_le (by positivity : 0 < zetaZeroFreeWidth s.im/4) hsep
  have he : 1/(zetaZeroFreeWidth s.im/4) = 4000*zetaLocalErrorBudget s.im := by
    have hA : zetaLocalErrorBudget s.im ≠ 0 := ne_of_gt
      (lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one s.im))
    unfold zetaZeroFreeWidth
    field_simp <;> ring
  exact h.trans_eq he

/-- Sum bound retaining all actual analytic multiplicities. -/
theorem zetaLocalZeroSum_norm_bound {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) :
    ‖∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
      (zetaZeroMultiplicity a:ℂ)/(s-a)‖ ≤
      (4000*zetaLocalErrorBudget s.im)*(zetaDiskZeroCount ((2:ℂ)+Complex.I*s.im) (5/4):ℝ) := by
  calc
    _ ≤ ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
        ‖(zetaZeroMultiplicity a:ℂ)/(s-a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
        (zetaZeroMultiplicity a:ℝ)*(4000*zetaLocalErrorBudget s.im) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [show (zetaZeroMultiplicity a:ℂ)/(s-a) =
        (zetaZeroMultiplicity a:ℂ)*(1/(s-a)) by ring, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (zetaLocalZero_reciprocal_bound hs ha) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, zetaDiskZeroCount, Nat.cast_sum, mul_comm]

def zetaContourBound (t : ℝ) : ℝ :=
  (4000*zetaLocalErrorBudget t+4)*
    (Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) +
    1216*Real.log (2*(1+3*(|t|+3)*(|t|+4)))

/-- Quantitative logarithmic-derivative control in a strip that crosses Re(s)=1.
This pole-removed statement includes s=1. -/
theorem zetaPoleRemoved_logDerivative_contour_bound {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv zetaPoleRemoved s/zetaPoleRemoved s‖ ≤ zetaContourBound s.im := by
  let c : ℂ := (2:ℂ)+Complex.I*s.im
  let N : ℝ := zetaDiskZeroCount c (5/4)
  let L : ℝ := Real.log (2*(1+3*(|s.im|+3)*(|s.im|+4)))
  have hmem := zetaQuarterStrip_mem_extended hs hs2
  have hinner : s ∈ closedBall c (5/4) := closedBall_subset_closedBall (by norm_num) hmem
  have houter : ‖s-c‖ ≤ 3/2 := (mem_closedBall_iff_norm.mp hmem).trans (by norm_num)
  have hnon := zetaPoleRemoved_ne_zero_explicit_strip
    (show 1-zetaZeroFreeWidth s.im ≤ s.re by have hw := zetaZeroFreeWidth_pos s.im; linarith)
  have he := zetaPoleRemoved_local_logDerivative hinner hnon
  have hzero := zetaLocalZeroSum_norm_bound hs
  have hH := zetaReflectedFunction_logDerivative_bound_extended s.im hmem
  have hC := reflectedZeroCorrection_outer_bound (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1) houter
  have hcount : N ≤ L/Real.log (6/5) := zetaDiskZeroCount_le s.im
  have hA : 0 < zetaLocalErrorBudget s.im := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one s.im)
  rw [he]
  have htriangle := (norm_add_le
    ((∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(s-a))+
      deriv (zetaReflectedFunction c) s/zetaReflectedFunction c s)
    (reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c s)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hcount' := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ 4000*zetaLocalErrorBudget s.im+4 by positivity)
  change _ ≤ (4000*zetaLocalErrorBudget s.im+4)*(L/Real.log (6/5))+1216*L
  change _ ≤ 4000*zetaLocalErrorBudget s.im*N at hzero
  change _ ≤ 1216*L at hH
  change _ ≤ 4*N at hC
  linarith

/-- The actual negative zeta logarithmic derivative is bounded with its pole
term kept explicit throughout the quarter-width strip. -/
theorem zetaNegativeLogDerivative_contour_bound {s : ℂ} (hne : s ≠ 1)
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖zetaNegativeLogDerivative s‖ ≤ 1/‖s-1‖+zetaContourBound s.im := by
  have hn := zeta_ne_zero_explicit_strip hne
    (show 1-zetaZeroFreeWidth s.im ≤ s.re by have hw := zetaZeroFreeWidth_pos s.im; linarith)
  have he : zetaNegativeLogDerivative s = 1/(s-1)-deriv zetaPoleRemoved s/zetaPoleRemoved s := by
    rw [zetaPoleRemoved_logDerivative hne hn]
    unfold zetaNegativeLogDerivative
    ring
  rw [he]
  have h := (norm_sub_le (1/(s-1)) (deriv zetaPoleRemoved s/zetaPoleRemoved s)).trans
    (add_le_add le_rfl (zetaPoleRemoved_logDerivative_contour_bound hs hs2))
  simpa only [norm_div, norm_one] using h

end
end JacobsthalFormal

end


section




/-! An absolutely integrable smoothed Perron kernel. The exponential convention
is x^s = exp(s log x); all applications below have x > 0. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

def perronVertical (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem perronVertical_re (σ t : ℝ) : (perronVertical σ t).re = σ := by
  simp [perronVertical]

@[simp] theorem perronVertical_im (σ t : ℝ) : (perronVertical σ t).im = t := by
  simp [perronVertical]

def smoothedPerronMultiplier (σ x t : ℝ) : ℂ :=
  Complex.exp (perronVertical σ t * (Real.log x : ℂ)) /
    (perronVertical σ t * (perronVertical σ t + 1))

theorem perronVertical_continuous (σ : ℝ) : Continuous (perronVertical σ) := by
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem perronVertical_denominator_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    perronVertical σ t * (perronVertical σ t + 1) ≠ 0 := by
  apply mul_ne_zero
  · intro h
    have := congrArg Complex.re h
    simp only [perronVertical_re, Complex.zero_re] at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, perronVertical_re, Complex.one_re, Complex.zero_re] at this
    linarith

/-- Quadratic decay in height, with no loss depending on the height. -/
theorem perronVertical_denominator_norm_lower {σ : ℝ} (hσ : 1 ≤ σ) (t : ℝ) :
    1 + t^2 ≤ ‖perronVertical σ t * (perronVertical σ t + 1)‖ := by
  have hsq : ‖perronVertical σ t‖^2 = σ^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hsq' : ‖perronVertical σ t + 1‖^2 = (σ+1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hn : ‖perronVertical σ t‖ ≤ ‖perronVertical σ t + 1‖ := by
    nlinarith [norm_nonneg (perronVertical σ t), norm_nonneg (perronVertical σ t + 1)]
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (perronVertical σ t))
  nlinarith

theorem smoothedPerronMultiplier_continuous {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Continuous (smoothedPerronMultiplier σ x) := by
  exact ((perronVertical_continuous σ).mul continuous_const).cexp.div
    ((perronVertical_continuous σ).mul ((perronVertical_continuous σ).add continuous_const))
    (perronVertical_denominator_ne_zero hσ)

theorem smoothedPerronMultiplier_norm_bound {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (t : ℝ) :
    ‖smoothedPerronMultiplier σ x t‖ ≤ x^σ * (1+t^2)⁻¹ := by
  have he : ‖Complex.exp (perronVertical σ t * (Real.log x : ℂ))‖ = x^σ := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
    simp [Complex.mul_re, mul_comm]
  rw [smoothedPerronMultiplier, norm_div, he, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity)
    (perronVertical_denominator_norm_lower hσ t)

theorem smoothedPerronMultiplier_integrable {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    Integrable (smoothedPerronMultiplier σ x) := by
  exact (integrable_inv_one_add_sq.const_mul (x^σ)).mono'
    (smoothedPerronMultiplier_continuous (by linarith) x).aestronglyMeasurable
    (ae_of_all _ (smoothedPerronMultiplier_norm_bound hσ hx))

/-- The normalized infinite vertical kernel, before evaluating its inverse transform. -/
def smoothedPerronKernel (σ x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, smoothedPerronMultiplier σ x t

end
end JacobsthalFormal

end


section



/-! A finite-height rectangle lying in the proved quarter-width zero-free strip. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
noncomputable section

theorem zetaLocalErrorBudget_mono_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaLocalErrorBudget u ≤ zetaLocalErrorBudget t := by
  have hp : (|u|+3)*(|u|+4) ≤ (|t|+3)*(|t|+4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hl := Real.log_le_log (by positivity :
      (0:ℝ) < 2*(1+3*(|u|+3)*(|u|+4)))
    (show 2*(1+3*(|u|+3)*(|u|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by nlinarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl
    zetaLocalRemainderCoefficient_pos.le)

theorem zetaZeroFreeWidth_antitone_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaZeroFreeWidth t ≤ zetaZeroFreeWidth u := by
  unfold zetaZeroFreeWidth
  exact div_le_div_of_nonneg_left (by norm_num)
    (by have := zetaLocalErrorBudget_ge_one u; linarith)
    (mul_le_mul_of_nonneg_left (zetaLocalErrorBudget_mono_abs hut) (by norm_num))

def zetaContourLeft (T : ℝ) : ℝ := 1-zetaZeroFreeWidth T/4

theorem zetaContourLeft_pos (T : ℝ) : 0 < zetaContourLeft T := by
  have := zetaZeroFreeWidth_le T
  unfold zetaContourLeft
  linarith

theorem zetaContourLeft_lt_one (T : ℝ) : zetaContourLeft T < 1 := by
  have := zetaZeroFreeWidth_pos T
  unfold zetaContourLeft
  linarith

def zetaContourRectangle (σ T : ℝ) : Set ℂ :=
  Icc (zetaContourLeft T) σ ×ℂ Icc (-T) T

theorem zetaContourRectangle_mem_quarter_strip {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) :
    1-zetaZeroFreeWidth s.im/4 ≤ s.re := by
  have ht : |s.im| ≤ |T| := (abs_le.mpr hs.2).trans (le_abs_self T)
  have hw := zetaZeroFreeWidth_antitone_abs ht
  have hr := hs.1.1
  change 1-zetaZeroFreeWidth T/4 ≤ s.re at hr
  linarith

theorem zetaContourRectangle_re_pos {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) : 0 < s.re :=
  (zetaContourLeft_pos T).trans_le hs.1.1

theorem zetaPoleRemoved_ne_zero_on_contour_rectangle {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) : zetaPoleRemoved s ≠ 0 := by
  apply zetaPoleRemoved_ne_zero_explicit_strip
  have h := zetaContourRectangle_mem_quarter_strip hs
  have hw := zetaZeroFreeWidth_pos s.im
  linarith

end
end JacobsthalFormal

end


section


/-! Absolute convergence and the infinite-height Perron sum/integral interchange
for the actual von Mangoldt series, not an assumed Dirichlet-series expansion. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

theorem zetaMangoldt_vertical_term_continuous (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n) := by
  exact (show Continuous (fun s => LSeries.term zetaMangoldtCoefficient s n) from
    continuous_iff_continuousAt.mpr (fun s =>
      (LSeries.hasDerivAt_term zetaMangoldtCoefficient n s).continuousAt)).comp
        (perronVertical_continuous σ)

theorem zetaNegativeLogDerivative_vertical_continuous {σ : ℝ} (hσ : 1 < σ) :
    Continuous (fun t => zetaNegativeLogDerivative (perronVertical σ t)) := by
  have hc := continuous_tsum (zetaMangoldt_vertical_term_continuous σ)
    (zetaMangoldtWeight_summable hσ)
    (fun n t => le_of_eq (by simpa using zetaMangoldt_term_norm (perronVertical σ t) n))
  convert hc using 1
  ext t
  exact zetaNegativeLogDerivative_eq_series (by simpa using hσ)

def zetaSmoothedPerronIntegrand (σ x t : ℝ) : ℂ :=
  zetaNegativeLogDerivative (perronVertical σ t) * smoothedPerronMultiplier σ x t

theorem zetaSmoothedPerron_term_norm_bound {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x)
    (n : ℕ) (t : ℝ) :
    ‖LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
      smoothedPerronMultiplier σ x t‖ ≤
      (zetaMangoldtWeight σ n * x^σ) * (1+t^2)⁻¹ := by
  rw [norm_mul, zetaMangoldt_term_norm, perronVertical_re, mul_assoc]
  exact mul_le_mul_of_nonneg_left (smoothedPerronMultiplier_norm_bound hσ.le hx t)
    (zetaMangoldtWeight_nonneg σ n)

theorem zetaSmoothedPerronIntegrand_norm_bound {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x)
    (t : ℝ) :
    ‖zetaSmoothedPerronIntegrand σ x t‖ ≤
      ((∑' n, zetaMangoldtWeight σ n) * x^σ) * (1+t^2)⁻¹ := by
  have hs : 1 < (perronVertical σ t).re := by simpa using hσ
  have hn : ‖zetaNegativeLogDerivative (perronVertical σ t)‖ ≤ ∑' n, zetaMangoldtWeight σ n := by
    rw [zetaNegativeLogDerivative_eq_series hs]
    simpa only [zetaMangoldt_term_norm, perronVertical_re] using
      norm_tsum_le_tsum_norm (zetaMangoldt_series_summable hs).norm
  rw [zetaSmoothedPerronIntegrand, norm_mul, mul_assoc]
  exact mul_le_mul hn (smoothedPerronMultiplier_norm_bound hσ.le hx t)
    (norm_nonneg _) (tsum_nonneg (zetaMangoldtWeight_nonneg σ))

theorem zetaSmoothedPerronIntegrand_integrable {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Integrable (zetaSmoothedPerronIntegrand σ x) := by
  exact (integrable_inv_one_add_sq.const_mul ((∑' n, zetaMangoldtWeight σ n)*x^σ)).mono'
    ((zetaNegativeLogDerivative_vertical_continuous hσ).mul
      (smoothedPerronMultiplier_continuous (by linarith) x)).aestronglyMeasurable
    (ae_of_all _ (zetaSmoothedPerronIntegrand_norm_bound hσ hx))

/-- The majorant is summable in n and integrable over the entire vertical line. -/
theorem zetaSmoothedPerron_hasSum_integral {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    HasSum (fun n => ∫ t : ℝ,
      LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
        smoothedPerronMultiplier σ x t)
      (∫ t : ℝ, zetaSmoothedPerronIntegrand σ x t) := by
  apply hasSum_integral_of_dominated_convergence
    (fun n t => (zetaMangoldtWeight σ n * x^σ) * (1+t^2)⁻¹)
  · intro n
    exact ((zetaMangoldt_vertical_term_continuous σ n).mul
      (smoothedPerronMultiplier_continuous (by linarith) x)).aestronglyMeasurable
  · intro n
    exact ae_of_all _ (zetaSmoothedPerron_term_norm_bound hσ hx n)
  · exact ae_of_all _ (fun t => ((zetaMangoldtWeight_summable hσ).mul_right (x^σ)).mul_right _)
  · simp only [tsum_mul_right]
    exact integrable_inv_one_add_sq.const_mul _
  · refine ae_of_all _ (fun t => ?_)
    have hs : 1 < (perronVertical σ t).re := by simpa using hσ
    simpa only [← zetaNegativeLogDerivative_eq_series hs, zetaSmoothedPerronIntegrand]
      using (zetaMangoldt_series_summable hs).hasSum.mul_right (smoothedPerronMultiplier σ x t)

/-- Multiplication by x^s converts each Dirichlet term to the kernel at x/n. -/
theorem zetaSmoothedPerron_term_factor {x : ℝ} (hx : 0 < x) (σ t : ℝ) (n : ℕ) :
    LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
        smoothedPerronMultiplier σ x t =
      (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronMultiplier σ (x/n) t := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : Complex.exp (perronVertical σ t * (Real.log x : ℂ)) / (n : ℂ)^(perronVertical σ t) =
      Complex.exp (perronVertical σ t * (Real.log (x/n) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub]
    congr 1
    rw [Real.log_div hx.ne' hnR.ne']
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le]
    push_cast
    ring
  rw [LSeries.term_of_ne_zero hn]
  dsimp [smoothedPerronMultiplier, zetaMangoldtCoefficient]
  rw [show (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^perronVertical σ t *
        (Complex.exp (perronVertical σ t * (Real.log x : ℂ)) /
          (perronVertical σ t * (perronVertical σ t + 1))) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (Complex.exp (perronVertical σ t * (Real.log x : ℂ)) / (n : ℂ)^perronVertical σ t) /
          (perronVertical σ t * (perronVertical σ t + 1)) by ring]
  rw [hp]
  ring

def zetaSmoothedPerronIntegral (σ x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, zetaSmoothedPerronIntegrand σ x t

/-- Actual -zeta'/zeta is now linked to the weighted Mangoldt kernel series. -/
theorem zetaSmoothedPerron_hasSum_kernel {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    HasSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n))
      (zetaSmoothedPerronIntegral σ x) := by
  have h := (zetaSmoothedPerron_hasSum_integral hσ hx).mul_left ((2*Real.pi : ℝ)⁻¹ : ℂ)
  convert h using 1
  · funext n
    simp only [zetaSmoothedPerron_term_factor hx, integral_const_mul,
      smoothedPerronKernel]
    ring
  · rfl

theorem zetaSmoothedPerron_eq_kernel_series {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x =
      ∑' n, (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) :=
  (zetaSmoothedPerron_hasSum_kernel hσ hx).tsum_eq.symm

end
end JacobsthalFormal

end


section




/-! The actual smoothed zeta integrand with its simple pole removed analytically.
The coefficient of 1/(s-1) is computed as x/2. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace JacobsthalFormal
open Set Filter
open scoped Topology
noncomputable section

def perronComplexMultiplier (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*(Real.log x : ℂ))/(s*(s+1))

theorem perronComplexMultiplier_differentiableAt (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (perronComplexMultiplier x) s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hn1 : s+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  unfold perronComplexMultiplier
  have hnum : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z * (Real.log x : ℂ))) s :=
    (differentiableAt_id.mul_const (Real.log x : ℂ)).cexp
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact hnum.div hden (mul_ne_zero hn hn1)

theorem perronComplexMultiplier_one {x : ℝ} (hx : 0 < x) :
    perronComplexMultiplier x 1 = (x : ℂ)/2 := by
  norm_num [perronComplexMultiplier, ← Complex.ofReal_exp, Real.exp_log hx]

theorem perronComplexMultiplier_dslope_differentiableAt (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (dslope (perronComplexMultiplier x) 1) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (perronComplexMultiplier x) {z : ℂ | 0 < z.re} :=
    fun z hz => (perronComplexMultiplier_differentiableAt x hz).differentiableWithinAt
  have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by norm_num)
  exact ((Complex.differentiableOn_dslope h1).mpr hd).differentiableAt (hopen.mem_nhds hs)

def zetaPerronFunction (x : ℝ) (s : ℂ) : ℂ :=
  zetaNegativeLogDerivative s * perronComplexMultiplier x s

def zetaPerronPoleRemoved (x : ℝ) (s : ℂ) : ℂ :=
  dslope (perronComplexMultiplier x) 1 s -
    perronComplexMultiplier x s * (deriv zetaPoleRemoved s/zetaPoleRemoved s)

theorem zetaPerronFunction_vertical (σ x t : ℝ) :
    zetaPerronFunction x (perronVertical σ t) = zetaSmoothedPerronIntegrand σ x t := rfl

/-- Analyticity across s=1 follows from the removable divided difference. -/
theorem zetaPerronPoleRemoved_differentiableAt (x : ℝ) {s : ℂ}
    (hs : 0 < s.re) (hn : zetaPoleRemoved s ≠ 0) :
    DifferentiableAt ℂ (zetaPerronPoleRemoved x) s := by
  have hg : AnalyticOnNhd ℂ zetaPoleRemoved univ :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  exact (perronComplexMultiplier_dslope_differentiableAt x hs).sub
    ((perronComplexMultiplier_differentiableAt x hs).mul
      ((hg.deriv s (mem_univ s)).differentiableAt.div (zetaPoleRemoved_differentiable s) hn))

theorem zetaPerronPoleRemoved_differentiableAt_one (x : ℝ) :
    DifferentiableAt ℂ (zetaPerronPoleRemoved x) 1 := by
  apply zetaPerronPoleRemoved_differentiableAt x (by norm_num)
  simp [zetaPoleRemoved]

/-- Exact decomposition of the actual integrand, not a presumed residue expansion. -/
theorem zetaPerronFunction_pole_decomposition {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : s ≠ 1) (hn : zetaPoleRemoved s ≠ 0) :
    zetaPerronFunction x s = ((x : ℂ)/2)/(s-1) + zetaPerronPoleRemoved x s := by
  have hz : riemannZeta s ≠ 0 := fun h => hn ((zetaPoleRemoved_zero_iff s).mpr ⟨hs,h⟩)
  have he : zetaNegativeLogDerivative s = 1/(s-1)-deriv zetaPoleRemoved s/zetaPoleRemoved s := by
    rw [zetaPoleRemoved_logDerivative hs hz]
    unfold zetaNegativeLogDerivative
    ring
  rw [zetaPerronFunction, he, zetaPerronPoleRemoved, dslope_of_ne _ hs,
    slope_def_field, perronComplexMultiplier_one hx]
  ring

/-- The pole coefficient is x/2 as a genuine punctured-neighborhood limit. -/
theorem zetaPerronFunction_residue_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s-1)*zetaPerronFunction x s) (𝓝[≠] 1) (𝓝 ((x : ℂ)/2)) := by
  have hG : zetaPoleRemoved (1 : ℂ) ≠ 0 := by simp [zetaPoleRemoved]
  have he : ∀ᶠ s in 𝓝 (1 : ℂ), zetaPoleRemoved s ≠ 0 :=
    (zetaPoleRemoved_differentiable.continuous.continuousAt).eventually_ne hG
  have hlim : Tendsto (fun s : ℂ => ((x : ℂ)/2)+(s-1)*zetaPerronPoleRemoved x s)
      (𝓝 (1 : ℂ)) (𝓝 ((x : ℂ)/2)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id.sub_const 1).mul (zetaPerronPoleRemoved_differentiableAt_one x).continuousAt)
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hsn hs
  have hs' : s ≠ 1 := hs
  rw [zetaPerronFunction_pole_decomposition hx hs' hsn]
  field_simp [sub_ne_zero.mpr hs'] <;> ring

end
end JacobsthalFormal

end


section




/-! Cauchy-Goursat on the actual finite-height zero-free rectangle. The pole-
removed zeta Perron integrand is holomorphic on the whole closed rectangle. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
open scoped Interval
noncomputable section

def perronRectangleBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ r in a..b, f (perronVertical r (-T))) - (∫ r in a..b, f (perronVertical r T)) +
    Complex.I*(∫ t in -T..T, f (perronVertical b t)) -
    Complex.I*(∫ t in -T..T, f (perronVertical a t))

theorem zetaPerronPoleRemoved_differentiableOn_rectangle (x σ T : ℝ) :
    DifferentiableOn ℂ (zetaPerronPoleRemoved x) (zetaContourRectangle σ T) := by
  intro s hs
  exact (zetaPerronPoleRemoved_differentiableAt x (zetaContourRectangle_re_pos hs)
    (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)).differentiableWithinAt

/-- A genuine boundary-integral identity for the constructed analytic function. -/
theorem zetaPerronPoleRemoved_rectangle_boundary (x : ℝ) {σ T : ℝ}
    (hσ : 1 < σ) (hT : 0 ≤ T) :
    perronRectangleBoundary (zetaPerronPoleRemoved x) (zetaContourLeft T) σ T = 0 := by
  have ha : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have ht : -T ≤ T := by linarith
  have hd : DifferentiableOn ℂ (zetaPerronPoleRemoved x)
      ([[zetaContourLeft T, σ]] ×ℂ [[-T,T]]) := by
    simpa only [uIcc_of_le ha, uIcc_of_le ht, zetaContourRectangle] using
      zetaPerronPoleRemoved_differentiableOn_rectangle x σ T
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (zetaPerronPoleRemoved x) (perronVertical (zetaContourLeft T) (-T)) (perronVertical σ T)
    (by simpa only [perronVertical_re, perronVertical_im] using hd)
  simp only [perronVertical_re, perronVertical_im, smul_eq_mul] at h
  simpa only [perronRectangleBoundary, perronVertical] using h

/-- Exact finite-height shift, with the horizontal contributions and their signs retained. -/
theorem zetaPerronPoleRemoved_vertical_shift (x : ℝ) {σ T : ℝ}
    (hσ : 1 < σ) (hT : 0 ≤ T) :
    (∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical (zetaContourLeft T) t)) +
        Complex.I * ((∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r (-T))) -
          ∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r T)) := by
  have h := zetaPerronPoleRemoved_rectangle_boundary x hσ hT
  unfold perronRectangleBoundary at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  linear_combination h

private theorem JacobsthalFormal_ZetaRegularizedContourShiftV224_rectangle_vertical_mem {σ T r t : ℝ}
    (hr : r ∈ Icc (zetaContourLeft T) σ) (ht : t ∈ Icc (-T) T) :
    perronVertical r t ∈ zetaContourRectangle σ T := by
  constructor
  · change (perronVertical r t).re ∈ Icc (zetaContourLeft T) σ
    simpa only [perronVertical_re] using hr
  · change (perronVertical r t).im ∈ Icc (-T) T
    simpa only [perronVertical_im] using ht

/-- The original integrand minus its computed pole term agrees with the analytic
extension on every boundary side. This does not assign a value to the pole integral. -/
theorem zetaPerron_corrected_rectangle_boundary {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    perronRectangleBoundary (fun s => zetaPerronFunction x s - ((x : ℂ)/2)/(s-1))
      (zetaContourLeft T) σ T = 0 := by
  have ha : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have ht : -T ≤ T := by linarith
  have he : ∀ s ∈ zetaContourRectangle σ T, s ≠ 1 →
      zetaPerronFunction x s - ((x : ℂ)/2)/(s-1) = zetaPerronPoleRemoved x s := by
    intro s hs hn
    rw [zetaPerronFunction_pole_decomposition hx hn (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)]
    ring
  have hhor : ∀ t ∈ ({-T,T} : Set ℝ),
      (∫ r in zetaContourLeft T..σ,
        zetaPerronFunction x (perronVertical r t)-((x : ℂ)/2)/(perronVertical r t-1)) =
      ∫ r in zetaContourLeft T..σ, zetaPerronPoleRemoved x (perronVertical r t) := by
    intro t hmem
    have htt : t ∈ Icc (-T) T := by rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff]
    have htn : t ≠ 0 := by rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff, ne_of_gt hT]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ha] at hr
    apply he _ (JacobsthalFormal_ZetaRegularizedContourShiftV224_rectangle_vertical_mem hr htt)
    intro h
    have := congrArg Complex.im h
    exact htn (by simpa using this)
  have hver : ∀ r ∈ ({zetaContourLeft T,σ} : Set ℝ),
      (∫ t in -T..T,
        zetaPerronFunction x (perronVertical r t)-((x : ℂ)/2)/(perronVertical r t-1)) =
      ∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical r t) := by
    intro r hmem
    have hrr : r ∈ Icc (zetaContourLeft T) σ := by
      rcases hmem with h|h <;> simp_all [Set.mem_singleton_iff]
    have hrn : r ≠ 1 := by
      rcases hmem with h|h
      · exact h ▸ (zetaContourLeft_lt_one T).ne
      · exact (Set.mem_singleton_iff.mp h) ▸ hσ.ne'
    apply intervalIntegral.integral_congr
    intro t htm
    rw [uIcc_of_le ht] at htm
    apply he _ (JacobsthalFormal_ZetaRegularizedContourShiftV224_rectangle_vertical_mem hrr htm)
    intro h
    have := congrArg Complex.re h
    exact hrn (by simpa using this)
  unfold perronRectangleBoundary
  rw [hhor (-T) (by simp), hhor T (by simp), hver σ (by simp), hver (zetaContourLeft T) (by simp)]
  exact zetaPerronPoleRemoved_rectangle_boundary x hσ hT.le

end
end JacobsthalFormal

end


section



/-! Explicit evaluation of the simple-pole integral around a rectangle, using
real arctangent and logarithm primitives and checking all four side signs. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

private theorem JacobsthalFormal_RectanglePoleIntegralV224_vertical_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    perronVertical r t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  exact hr (by simpa using this)

theorem rectanglePole_vertical_continuous {r : ℝ} (hr : r ≠ 0) :
    Continuous (fun t : ℝ => 1/perronVertical r t) := by
  have hc : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  exact hc.div (perronVertical_continuous r) (JacobsthalFormal_RectanglePoleIntegralV224_vertical_ne_zero hr)

theorem rectanglePole_horizontal_continuous {t : ℝ} (ht : t ≠ 0) :
    Continuous (fun r => 1/(perronVertical r t-1)) := by
  apply continuous_const.div
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
  intro r h
  have := congrArg Complex.im h
  exact ht (by simpa using this)

private def JacobsthalFormal_RectanglePoleIntegralV224_verticalPolePrimitive (r t : ℝ) : ℂ :=
  (Real.arctan (t/r) : ℂ) - Complex.I/2*(Real.log (r^2+t^2) : ℂ)

private theorem JacobsthalFormal_RectanglePoleIntegralV224_verticalPolePrimitive_deriv {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (JacobsthalFormal_RectanglePoleIntegralV224_verticalPolePrimitive r) (1/perronVertical r t) t := by
  have hq : 0 < r^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg t)
  have ha := ((hasDerivAt_id t).div_const r).arctan.ofReal_comp
  have hl := (((hasDerivAt_const t (r^2)).add ((hasDerivAt_id t).pow 2)).log hq.ne').ofReal_comp
  have h := ha.sub (hl.const_mul (Complex.I/2))
  convert h using 1
  · funext y
    rfl
  · simp only [id_eq, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, pow_one, zero_add, mul_one]
    unfold perronVertical
    push_cast
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hqC : (r : ℂ)^2+(t : ℂ)^2 ≠ 0 := by exact_mod_cast hq.ne'
    have hd := JacobsthalFormal_RectanglePoleIntegralV224_vertical_ne_zero hr t
    dsimp [perronVertical] at hd
    field_simp [hrC, hqC, hd]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The imaginary logarithm terms cancel at the symmetric endpoints. -/
theorem rectanglePole_vertical_integral {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    (∫ t in -T..T, 1/perronVertical r t) = 2*(Real.arctan (T/r) : ℂ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => JacobsthalFormal_RectanglePoleIntegralV224_verticalPolePrimitive_deriv hr t)
    ((rectanglePole_vertical_continuous hr).intervalIntegrable _ _)]
  simp [JacobsthalFormal_RectanglePoleIntegralV224_verticalPolePrimitive, Real.arctan_neg, neg_div]
  ring

private theorem JacobsthalFormal_RectanglePoleIntegralV224_horizontalPoleDifference_deriv {T : ℝ} (hT : T ≠ 0) (r : ℝ) :
    HasDerivAt (fun u : ℝ => 2*Complex.I*(Real.arctan ((u-1)/T) : ℂ))
      (1/(perronVertical r (-T)-1)-1/(perronVertical r T-1)) r := by
  have hq : 0 < (r-1)^2+T^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hT)
  have ha : HasDerivAt (fun u : ℝ => Real.arctan ((u-1)/T))
      (T/((r-1)^2+T^2)) r := by
    convert (((hasDerivAt_id r).sub_const 1).div_const T).arctan using 1
    · funext u
      rfl
    · simp only [id_eq]
      field_simp [hT, hq.ne'] <;> ring
  have h := ha.ofReal_comp.const_mul (2*Complex.I)
  convert h using 1
  dsimp [perronVertical]
  push_cast
  simp only [neg_mul, ← sub_eq_add_neg]
  have hp : (r : ℂ)-(T : ℂ)*Complex.I-1 ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hT this
  have hm : (r : ℂ)+(T : ℂ)*Complex.I-1 ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hT this
  have hqC : ((r : ℂ)-1)^2+(T : ℂ)^2 ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hp, hm, hqC]
  ring_nf
  rw [show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

theorem rectanglePole_horizontal_difference {T : ℝ} (hT : T ≠ 0) (a b : ℝ) :
    (∫ r in a..b, 1/(perronVertical r (-T)-1)) -
      (∫ r in a..b, 1/(perronVertical r T-1)) =
        2*Complex.I*((Real.arctan ((b-1)/T) : ℂ)-(Real.arctan ((a-1)/T) : ℂ)) := by
  have hl : IntervalIntegrable (fun r => 1/(perronVertical r (-T)-1)) volume a b :=
    (rectanglePole_horizontal_continuous (neg_ne_zero.mpr hT)).intervalIntegrable a b
  have hu : IntervalIntegrable (fun r => 1/(perronVertical r T-1)) volume a b :=
    (rectanglePole_horizontal_continuous hT).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub hl hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => JacobsthalFormal_RectanglePoleIntegralV224_horizontalPoleDifference_deriv hT r)
      (hl.sub hu)]
  ring

/-- Counterclockwise integral of the actual simple pole, with the pole inside. -/
theorem rectanglePole_boundary_integral {a b T : ℝ}
    (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    perronRectangleBoundary (fun s => 1/(s-1)) a b T = 2*(Real.pi : ℂ)*Complex.I := by
  have hav : ∀ t, perronVertical a t-1 = perronVertical (a-1) t := by
    intro t
    simp only [perronVertical, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hbv : ∀ t, perronVertical b t-1 = perronVertical (b-1) t := by
    intro t
    simp only [perronVertical, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hpa := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr ha) hT)
  have hpb := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hb) hT)
  rw [inv_div] at hpa hpb
  unfold perronRectangleBoundary
  rw [rectanglePole_horizontal_difference hT.ne',
    show (fun t => 1/(perronVertical b t-1)) = (fun t => 1/perronVertical (b-1) t) by funext t; rw [hbv],
    show (fun t => 1/(perronVertical a t-1)) = (fun t => 1/perronVertical (a-1) t) by funext t; rw [hav],
    rectanglePole_vertical_integral (sub_ne_zero.mpr hb.ne'),
    rectanglePole_vertical_integral (sub_ne_zero.mpr ha.ne), hpa, hpb]
  push_cast
  ring

end
end JacobsthalFormal

end


section


/-! Integrability on all four sides and justified linearity of rectangular
boundary integrals, instantiated for the actual zeta Perron integrand. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

structure PerronRectangleIntegrable (f : ℂ → ℂ) (a b T : ℝ) : Prop where
  bottom : IntervalIntegrable (fun r => f (perronVertical r (-T))) volume a b
  top : IntervalIntegrable (fun r => f (perronVertical r T)) volume a b
  right : IntervalIntegrable (fun t => f (perronVertical b t)) volume (-T) T
  left : IntervalIntegrable (fun t => f (perronVertical a t)) volume (-T) T

theorem perronRectangleBoundary_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : PerronRectangleIntegrable f a b T) (hg : PerronRectangleIntegrable g a b T) :
    perronRectangleBoundary (fun s => f s-g s) a b T =
      perronRectangleBoundary f a b T - perronRectangleBoundary g a b T := by
  unfold perronRectangleBoundary
  rw [intervalIntegral.integral_sub hf.bottom hg.bottom,
    intervalIntegral.integral_sub hf.top hg.top,
    intervalIntegral.integral_sub hf.right hg.right,
    intervalIntegral.integral_sub hf.left hg.left]
  ring

theorem perronRectangleBoundary_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    perronRectangleBoundary (fun s => c*f s) a b T = c*perronRectangleBoundary f a b T := by
  simp only [perronRectangleBoundary, intervalIntegral.integral_const_mul]
  ring

theorem PerronRectangleIntegrable.const_mul {f : ℂ → ℂ} {a b T : ℝ}
    (hf : PerronRectangleIntegrable f a b T) (c : ℂ) :
    PerronRectangleIntegrable (fun s => c*f s) a b T :=
  ⟨hf.bottom.const_mul c, hf.top.const_mul c, hf.right.const_mul c, hf.left.const_mul c⟩

private theorem JacobsthalFormal_PerronRectangleLinearityV224_rectangleIntegrable_of_continuousAt {f : ℂ → ℂ} {a b T : ℝ}
    (ha : a < 1) (hb : 1 < b) (hT : 0 < T)
    (hf : ∀ s ∈ Icc a b ×ℂ Icc (-T) T, s ≠ 1 → ContinuousAt f s) :
    PerronRectangleIntegrable f a b T := by
  have hab : a ≤ b := ha.le.trans hb.le
  have hTT : -T ≤ T := by linarith
  have hp (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      perronVertical r t ∈ Icc a b ×ℂ Icc (-T) T := by
    constructor
    · change (perronVertical r t).re ∈ Icc a b
      simpa using hr
    · change (perronVertical r t).im ∈ Icc (-T) T
      simpa using ht
  have hhor (t : ℝ) (ht : t = -T ∨ t = T) :
      IntervalIntegrable (fun r => f (perronVertical r t)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply continuousOn_of_forall_continuousAt
    intro r hr
    have htt : t ∈ Icc (-T) T := by rcases ht with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : perronVertical r t ≠ 1 := by
      intro he
      have hi : t = 0 := by simpa using congrArg Complex.im he
      rcases ht with h|h <;> linarith
    have hc : Continuous (fun u : ℝ => perronVertical u t) :=
      Complex.continuous_ofReal.add continuous_const
    exact (hf _ (hp r t hr htt) hne).comp (f := fun u : ℝ => perronVertical u t) hc.continuousAt
  have hver (r : ℝ) (hr : r = a ∨ r = b) :
      IntervalIntegrable (fun t => f (perronVertical r t)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hTT
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have hrr : r ∈ Icc a b := by rcases hr with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : perronVertical r t ≠ 1 := by
      intro he
      have hi : r = 1 := by simpa using congrArg Complex.re he
      rcases hr with h|h <;> linarith
    exact (hf _ (hp r t hrr ht) hne).comp (perronVertical_continuous r).continuousAt
  exact ⟨hhor _ (Or.inl rfl), hhor _ (Or.inr rfl), hver _ (Or.inr rfl), hver _ (Or.inl rfl)⟩

theorem rectanglePole_integrable {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    PerronRectangleIntegrable (fun s => 1/(s-1)) a b T := by
  apply JacobsthalFormal_PerronRectangleLinearityV224_rectangleIntegrable_of_continuousAt ha hb hT
  intro s _ hs
  have hnum : ContinuousAt (fun _ : ℂ => (1 : ℂ)) s := continuousAt_const
  have hden : ContinuousAt (fun z : ℂ => z - 1) s := continuousAt_id.sub continuousAt_const
  exact hnum.div hden (sub_ne_zero.mpr hs)

theorem zetaPerronFunction_continuousAt {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : 0 < s.re) (hne : s ≠ 1) (hG : zetaPoleRemoved s ≠ 0) :
    ContinuousAt (zetaPerronFunction x) s := by
  have hc : ContinuousAt (fun z => ((x : ℂ)/2)/(z-1)+zetaPerronPoleRemoved x z) s :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hne)).add
      (zetaPerronPoleRemoved_differentiableAt x hs hG).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hne,
    (zetaPoleRemoved_differentiable.continuous.continuousAt).eventually_ne hG] with z hz hzg
  exact zetaPerronFunction_pole_decomposition hx hz hzg

/-- Integrability of the actual function on each side is proved from the zero-free rectangle. -/
theorem zetaPerronFunction_rectangleIntegrable {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    PerronRectangleIntegrable (zetaPerronFunction x) (zetaContourLeft T) σ T := by
  apply JacobsthalFormal_PerronRectangleLinearityV224_rectangleIntegrable_of_continuousAt (zetaContourLeft_lt_one T) hσ hT
  intro s hs hne
  exact zetaPerronFunction_continuousAt hx (zetaContourRectangle_re_pos hs) hne
    (zetaPoleRemoved_ne_zero_on_contour_rectangle hs)

end
end JacobsthalFormal

end


section



/-! The Mellin transform of the continuous triangular cutoff. Its explicit
transform will evaluate the previously constructed Perron kernel. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
noncomputable section

def perronTriangle (u : ℝ) : ℂ := (max (1-u) 0 : ℝ)

theorem perronTriangle_continuous : Continuous perronTriangle := by
  exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)

private theorem JacobsthalFormal_PerronTriangleMellinV224_triangle_mellin_integrand {s : ℂ} {u : ℝ} (hu : 0 < u) :
    (u : ℂ)^(s-1) • perronTriangle u =
      (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s) u := by
  by_cases h1 : u ≤ 1
  · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu,h1⟩)]
    have hp : (u : ℂ)^(s-1)*(u : ℂ) = (u : ℂ)^s := by
      calc
        _ = (u : ℂ)^(s-1)*(u : ℂ)^(1 : ℂ) := by rw [Complex.cpow_one]
        _ = (u : ℂ)^((s-1)+1) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')).symm
        _ = _ := by rw [sub_add_cancel]
    simp only [perronTriangle, max_eq_left (sub_nonneg.mpr h1), Complex.ofReal_sub,
      Complex.ofReal_one, smul_eq_mul, mul_sub, mul_one, hp]
  · rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2)]
    simp [perronTriangle, max_eq_right (by linarith : 1-u ≤ 0)]

private theorem JacobsthalFormal_PerronTriangleMellinV224_triangle_power_difference_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s) (Ioc (0 : ℝ) 1) := by
  have h1 : -1 < (s-1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2 : -1 < s.re := by linarith
  exact ((intervalIntegral.intervalIntegrable_cpow' h1).sub (intervalIntegral.intervalIntegrable_cpow' h2)).1

theorem perronTriangle_mellinConvergent {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent perronTriangle s := by
  have hi : Integrable ((Ioc (0 : ℝ) 1).indicator
      (fun t : ℝ => (t : ℂ)^(s-1)-(t : ℂ)^s)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (JacobsthalFormal_PerronTriangleMellinV224_triangle_power_difference_integrable hs)
  exact hi.integrableOn.congr_fun (fun u hu => (JacobsthalFormal_PerronTriangleMellinV224_triangle_mellin_integrand hu).symm) measurableSet_Ioi

/-- The transform is computed from the two complex power integrals, including convergence. -/
theorem perronTriangle_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin perronTriangle s = 1/(s*(s+1)) := by
  have h1 : -1 < (s-1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2 : -1 < s.re := by linarith
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  have hn1 : s+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun u hu => JacobsthalFormal_PerronTriangleMellinV224_triangle_mellin_integrand hu),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_cpow' h1) (intervalIntegral.intervalIntegrable_cpow' h2),
    integral_cpow (Or.inl h1), integral_cpow (Or.inl h2)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_add_cancel, Complex.one_cpow,
    Complex.zero_cpow hn, Complex.zero_cpow hn1, sub_zero]
  field_simp [hn, hn1] <;> ring

end
end JacobsthalFormal

end


section


/-! Evaluation of the infinite-height smoothed Perron kernel by Mellin inversion,
including the transition point. No contour or inverse-transform formula is assumed. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

theorem perronTriangle_verticalIntegrable {σ : ℝ} (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable (mellin perronTriangle) σ := by
  have hm := smoothedPerronMultiplier_integrable hσ (show (0 : ℝ) < 1 by norm_num)
  change Integrable (fun t => mellin perronTriangle (perronVertical σ t))
  convert hm using 1
  ext t
  rw [perronTriangle_mellin (by simp; linarith)]
  simp [smoothedPerronMultiplier]

private theorem JacobsthalFormal_PerronKernelEvaluationV224_inverse_triangle_integrand {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (t : ℝ) :
    ((y⁻¹ : ℝ) : ℂ)^(-perronVertical σ t) •
        mellin perronTriangle (perronVertical σ t) = smoothedPerronMultiplier σ y t := by
  have he : ((y⁻¹ : ℝ) : ℂ)^(-perronVertical σ t) =
      Complex.exp (perronVertical σ t * (Real.log y : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hy.ne')),
      ← Complex.ofReal_log (inv_nonneg.mpr hy.le), Real.log_inv]
    congr 1
    push_cast
    ring
  rw [he, perronTriangle_mellin (by simp; linarith), smul_eq_mul,
    smoothedPerronMultiplier, mul_one_div]

/-- The continuous endpoint y=1 is included in the exact inverse formula. -/
theorem smoothedPerronKernel_eq_max {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) :
    smoothedPerronKernel σ y = (max (1-y⁻¹) 0 : ℝ) := by
  have hi := mellinInv_mellin_eq σ perronTriangle (inv_pos.mpr hy)
    (perronTriangle_mellinConvergent (by simpa using (show 0 < σ by linarith)))
    (perronTriangle_verticalIntegrable hσ) (perronTriangle_continuous.continuousAt)
  have he : mellinInv σ (mellin perronTriangle) y⁻¹ = smoothedPerronKernel σ y := by
    rw [mellinInv, smoothedPerronKernel]
    simp only [one_div, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      simpa only [perronVertical, Complex.ofReal_inv] using JacobsthalFormal_PerronKernelEvaluationV224_inverse_triangle_integrand hσ hy t)
  rw [he] at hi
  exact hi

theorem smoothedPerronKernel_eq_zero {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (hy1 : y ≤ 1) :
    smoothedPerronKernel σ y = 0 := by
  rw [smoothedPerronKernel_eq_max hσ hy, max_eq_right]
  · rfl
  · have h := (one_le_inv₀ hy).mpr hy1
    linarith

theorem smoothedPerronKernel_eq_one_sub_inv {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 1 ≤ y) :
    smoothedPerronKernel σ y = (1-y⁻¹ : ℝ) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [smoothedPerronKernel_eq_max hσ hy0, max_eq_left]
  have h := (inv_le_one₀ hy0).mpr hy
  linarith

end
end JacobsthalFormal

end


section



/-! Explicit finite-height errors for the absolutely convergent Perron integrals.
The infinite integral has not yet been evaluated by inversion or contour shifting. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
noncomputable section

private theorem JacobsthalFormal_PerronTruncationV224_arctan_le_nonneg_argument {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have h := intervalIntegral.integral_mono_on hy
    (integrable_inv_one_add_sq.intervalIntegrable : IntervalIntegrable
      (fun t : ℝ => (1+t^2)⁻¹) volume 0 y)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 y)
    (fun t _ => (inv_le_one₀ (by positivity : (0 : ℝ) < 1+t^2)).mpr (by nlinarith))
  simpa using h

/-- A whole-line norm estimate for the common quadratic majorant. -/
theorem perronIntegral_norm_of_quadratic_bound {f : ℝ → ℂ} {C : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖∫ t : ℝ, f t‖ ≤ C * Real.pi := by
  have h := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ hb)
  simpa only [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq] using h

/-- Both discarded tails are retained; the cutoff may be any real height. -/
theorem perronIntegral_truncation_arctan_bound {f : ℝ → ℂ} {C : ℝ}
    (hf : Integrable f) (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) (T : ℝ) :
    ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ ≤ 2*C*(Real.pi/2-Real.arctan T) := by
  have hleft : ‖∫ t in Iic (-T), f t‖ ≤ C*(Real.pi/2-Real.arctan T) := by
    have h := norm_integral_le_of_norm_le
      ((integrable_inv_one_add_sq.const_mul C).integrableOn (s := Iic (-T))) (ae_of_all _ hb)
    simpa only [MeasureTheory.integral_const_mul, integral_Iic_inv_one_add_sq, Real.arctan_neg,
      neg_add_eq_sub] using h
  have hright : ‖∫ t in Ioi T, f t‖ ≤ C*(Real.pi/2-Real.arctan T) := by
    have h := norm_integral_le_of_norm_le
      ((integrable_inv_one_add_sq.const_mul C).integrableOn (s := Ioi T)) (ae_of_all _ hb)
    simpa only [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq] using h
  have he : (∫ t : ℝ, f t) - ∫ t in -T..T, f t =
      (∫ t in Iic (-T), f t) + ∫ t in Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi
      (hf.integrableOn (s := Iic T)) (hf.integrableOn (s := Ioi T)),
      ← intervalIntegral.integral_Iic_sub_Iic
        (hf.integrableOn (s := Iic (-T))) (hf.integrableOn (s := Iic T))]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

/-- An explicit O(1/T) error, without assuming a convergence rate. -/
theorem perronIntegral_truncation_bound {f : ℝ → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hf : Integrable f) (hb : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹)
    (hT : 0 < T) :
    ‖(∫ t : ℝ, f t) - ∫ t in -T..T, f t‖ ≤ 2*C/T := by
  have ha : Real.pi/2-Real.arctan T ≤ T⁻¹ := by
    rw [← Real.arctan_inv_of_pos hT]
    exact JacobsthalFormal_PerronTruncationV224_arctan_le_nonneg_argument (inv_nonneg.mpr hT.le)
  exact (perronIntegral_truncation_arctan_bound hf hb T).trans
    (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C))

private theorem JacobsthalFormal_PerronTruncationV224_perron_normalization_norm :
    ‖((2*Real.pi : ℝ)⁻¹ : ℂ)‖ = (2*Real.pi)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem smoothedPerronKernel_norm_bound {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    ‖smoothedPerronKernel σ x‖ ≤ x^σ/2 := by
  have hb := perronIntegral_norm_of_quadratic_bound (smoothedPerronMultiplier_norm_bound hσ hx)
  rw [smoothedPerronKernel, norm_mul, JacobsthalFormal_PerronTruncationV224_perron_normalization_norm]
  calc
    (2*Real.pi)⁻¹ * ‖∫ t : ℝ, smoothedPerronMultiplier σ x t‖ ≤
      (2*Real.pi)⁻¹ * (x^σ*Real.pi) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = x^σ/2 := by field_simp <;> ring

def zetaSmoothedPerronTruncated (σ x T : ℝ) : ℂ :=
  ((2*Real.pi : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, zetaSmoothedPerronIntegrand σ x t

theorem zetaSmoothedPerron_truncation_bound {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖zetaSmoothedPerronIntegral σ x - zetaSmoothedPerronTruncated σ x T‖ ≤
      ((∑' n, zetaMangoldtWeight σ n)*x^σ)/(Real.pi*T) := by
  have hb := perronIntegral_truncation_bound
    (mul_nonneg (tsum_nonneg (zetaMangoldtWeight_nonneg σ)) (Real.rpow_nonneg hx.le _))
    (zetaSmoothedPerronIntegrand_integrable hσ hx)
    (zetaSmoothedPerronIntegrand_norm_bound hσ hx) hT
  rw [zetaSmoothedPerronIntegral, zetaSmoothedPerronTruncated, ← mul_sub,
    norm_mul, JacobsthalFormal_PerronTruncationV224_perron_normalization_norm]
  calc
    _ ≤ (2*Real.pi)⁻¹ * (2*((∑' n, zetaMangoldtWeight σ n)*x^σ)/T) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp <;> ring

/-- The weighted kernel series is absolutely convergent, not only conditionally summable. -/
theorem zetaSmoothedPerron_kernel_series_summable_norm {σ x : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) :
    Summable (fun n => ‖(ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n)‖) := by
  apply ((zetaMangoldtWeight_summable hσ).mul_right (x^σ/2)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro n
  have he : (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) =
      ((2*Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ,
        LSeries.term zetaMangoldtCoefficient (perronVertical σ t) n *
          smoothedPerronMultiplier σ x t := by
    simp only [zetaSmoothedPerron_term_factor hx, MeasureTheory.integral_const_mul, smoothedPerronKernel]
    ring
  rw [he, norm_mul, JacobsthalFormal_PerronTruncationV224_perron_normalization_norm]
  have hb := perronIntegral_norm_of_quadratic_bound (zetaSmoothedPerron_term_norm_bound hσ hx n)
  calc
    _ ≤ (2*Real.pi)⁻¹ * ((zetaMangoldtWeight σ n*x^σ)*Real.pi) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp <;> ring

/-- The truncation bound with an entirely explicit coefficient. -/
theorem zetaSmoothedPerron_truncation_explicit {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖zetaSmoothedPerronIntegral σ x - zetaSmoothedPerronTruncated σ x T‖ ≤
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  have hb : (∑' n, zetaMangoldtWeight σ n) ≤ 2*(σ+1)/(σ-1)^2 := by
    rw [← zetaNegativeLogDerivative_real_series hσ]
    exact (Complex.re_le_norm _).trans (zetaNegativeLogDerivative_norm_upper hσ)
  calc
    _ ≤ ((∑' n, zetaMangoldtWeight σ n)*x^σ)/(Real.pi*T) :=
      zetaSmoothedPerron_truncation_bound hσ hx hT
    _ ≤ (2*(σ+1)/(σ-1)^2*x^σ)/(Real.pi*T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx.le _))
        (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Finite-height integrals converge to the actual infinite vertical integral. -/
theorem zetaSmoothedPerronTruncated_tendsto {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Filter.Tendsto (zetaSmoothedPerronTruncated σ x) Filter.atTop
      (nhds (zetaSmoothedPerronIntegral σ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun T : ℝ =>
      (((∑' n, zetaMangoldtWeight σ n)*x^σ)/Real.pi)*T⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (((∑' n, zetaMangoldtWeight σ n)*x^σ)/Real.pi)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_sub_rev]
  simpa only [div_mul_eq_div_mul_one_div, one_div] using zetaSmoothedPerron_truncation_bound hσ hx hT

end
end JacobsthalFormal

end


section



/-! The Perron integral is identified with the actual finite smoothed Mangoldt
sum. The integral is therefore real, independent of the integration abscissa,
and has the previously proved explicit finite-height error. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def smoothedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n * (1-(n : ℝ)/x)

theorem zetaPerron_kernel_term_of_le {σ x : ℝ} (hσ : 1 ≤ σ)
    {n : ℕ} (hnx : (n : ℝ) ≤ x) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) =
      ((ArithmeticFunction.vonMangoldt n * (1-(n : ℝ)/x) : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [smoothedPerronKernel_eq_one_sub_inv hσ ((one_le_div hnR).mpr hnx), inv_div]
  push_cast
  rfl

theorem zetaPerron_kernel_term_of_lt {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    {n : ℕ} (hxn : x < n) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) = 0 := by
  have hnR : (0 : ℝ) < n := hx.trans hxn
  rw [smoothedPerronKernel_eq_zero hσ (div_pos hx hnR) ((div_le_one hnR).mpr hxn.le), mul_zero]

/-- Exact infinite-height Perron formula for the finite, linearly smoothed sum. -/
theorem zetaSmoothedPerron_eq_smoothedMangoldtSum {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x = (smoothedMangoldtSum x : ℂ) := by
  rw [zetaSmoothedPerron_eq_kernel_series hσ hx]
  have hz : ∀ n ∉ Finset.range (⌊x⌋₊+1),
      (ArithmeticFunction.vonMangoldt n : ℂ) * smoothedPerronKernel σ (x/n) = 0 := by
    intro n hn
    have hn' : ⌊x⌋₊ < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    exact zetaPerron_kernel_term_of_lt hσ.le hx (Nat.lt_of_floor_lt hn')
  rw [tsum_eq_sum hz, smoothedMangoldtSum]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast] using
    zetaPerron_kernel_term_of_le hσ.le ((Nat.le_floor_iff hx.le).mp hn')

theorem zetaSmoothedPerron_abscissa_independent {σ τ x : ℝ}
    (hσ : 1 < σ) (hτ : 1 < τ) (hx : 0 < x) :
    zetaSmoothedPerronIntegral σ x = zetaSmoothedPerronIntegral τ x := by
  rw [zetaSmoothedPerron_eq_smoothedMangoldtSum hσ hx,
    zetaSmoothedPerron_eq_smoothedMangoldtSum hτ hx]

theorem smoothedMangoldtSum_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ smoothedMangoldtSum x := by
  apply Finset.sum_nonneg
  intro n hn
  have hnx : (n : ℝ) ≤ x :=
    (Nat.le_floor_iff hx.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr ((div_le_one hx).mpr hnx))

/-- The truncation estimate now approximates a finite arithmetic sum. -/
theorem smoothedMangoldtSum_perron_approximation {σ x T : ℝ}
    (hσ : 1 < σ) (hx : 0 < x) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ) - zetaSmoothedPerronTruncated σ x T‖ ≤
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  rw [← zetaSmoothedPerron_eq_smoothedMangoldtSum hσ hx]
  exact zetaSmoothedPerron_truncation_explicit hσ hx hT

end
end JacobsthalFormal

end


section



/-! The full rectangular contour shift for the actual Perron integrand, with
the numerical pole contribution restored and the arithmetic truncation error. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

/-- Restoring the elementary pole integral to the proved corrected boundary identity. -/
theorem zetaPerronFunction_rectangle_boundary {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    perronRectangleBoundary (zetaPerronFunction x) (zetaContourLeft T) σ T =
      2*(Real.pi : ℂ)*Complex.I*((x : ℂ)/2) := by
  have hf := zetaPerronFunction_rectangleIntegrable hx hσ hT
  have hp : PerronRectangleIntegrable (fun s => ((x : ℂ)/2)/(s-1))
      (zetaContourLeft T) σ T := by
    simpa only [mul_one_div] using
      (rectanglePole_integrable (zetaContourLeft_lt_one T) hσ hT).const_mul ((x : ℂ)/2)
  have h := zetaPerron_corrected_rectangle_boundary hx hσ hT
  rw [perronRectangleBoundary_sub hf hp] at h
  rw [sub_eq_zero] at h
  rw [h]
  have he : (fun s : ℂ => ((x : ℂ)/2)/(s-1)) = (fun s => ((x : ℂ)/2)*(1/(s-1))) := by
    funext s
    ring
  rw [he, perronRectangleBoundary_const_mul,
    rectanglePole_boundary_integral (zetaContourLeft_lt_one T) hσ hT]
  ring

/-- Full finite-height shift of the original, unregularized function. -/
theorem zetaPerronFunction_vertical_shift {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    (∫ t in -T..T, zetaPerronFunction x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronFunction x (perronVertical (zetaContourLeft T) t)) +
        2*(Real.pi : ℂ)*((x : ℂ)/2) +
        Complex.I*((∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T)) := by
  have h := zetaPerronFunction_rectangle_boundary hx hσ hT
  unfold perronRectangleBoundary at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  linear_combination h

def zetaPerronHorizontalCorrection (σ x T : ℝ) : ℂ :=
  Complex.I/(2*(Real.pi : ℂ))*
    ((∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T))) -
      ∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T))

/-- The normalized shift displays the exact main term x/2 and both remaining contour pieces. -/
theorem zetaSmoothedPerronTruncated_shift {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    zetaSmoothedPerronTruncated σ x T = (x : ℂ)/2 +
      zetaSmoothedPerronTruncated (zetaContourLeft T) x T + zetaPerronHorizontalCorrection σ x T := by
  unfold zetaSmoothedPerronTruncated zetaPerronHorizontalCorrection
  simp_rw [← zetaPerronFunction_vertical]
  rw [zetaPerronFunction_vertical_shift hx hσ hT]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- A finite arithmetic sum is approximated by the shifted contour plus its pole term. -/
theorem smoothedMangoldtSum_shifted_perron_approximation {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ) - ((x : ℂ)/2 +
      zetaSmoothedPerronTruncated (zetaContourLeft T) x T + zetaPerronHorizontalCorrection σ x T)‖ ≤
        (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  rw [← zetaSmoothedPerronTruncated_shift hx hσ hT]
  exact smoothedMangoldtSum_perron_approximation hσ hx hT

/-- Reduction of the arithmetic error to the actual remaining contour integrals. -/
theorem smoothedMangoldtSum_contour_error_bound {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ)-(x : ℂ)/2‖ ≤
      ‖zetaSmoothedPerronTruncated (zetaContourLeft T) x T‖ +
        ‖zetaPerronHorizontalCorrection σ x T‖ + (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  let A : ℂ := (smoothedMangoldtSum x : ℂ)
  let c : ℂ := (x : ℂ)/2
  let L := zetaSmoothedPerronTruncated (zetaContourLeft T) x T
  let H := zetaPerronHorizontalCorrection σ x T
  have he : A-c = (A-(c+L+H))+(L+H) := by ring
  have hb := smoothedMangoldtSum_shifted_perron_approximation hx hσ hT
  change ‖A-c‖ ≤ ‖L‖+‖H‖+_
  rw [he]
  have h1 := norm_add_le (A-(c+L+H)) (L+H)
  have h2 := norm_add_le L H
  change ‖A-(c+L+H)‖ ≤ _ at hb
  linarith

end
end JacobsthalFormal

end


section


/-! Explicit pointwise majorants on the actual shifted Perron contour. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
noncomputable section

private theorem JacobsthalFormal_ZetaContourMajorantsV224_contourLog_nonneg (t : ℝ) :
    0 ≤ Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_nonneg
  nlinarith [abs_nonneg t, sq_nonneg (|t|)]

private theorem JacobsthalFormal_ZetaContourMajorantsV224_contourLog_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    Real.log (2*(1+3*(|u|+3)*(|u|+4))) ≤
      Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  apply Real.log_le_log (by positivity)
  have := mul_le_mul (show |u|+3 ≤ |t|+3 by linarith)
    (show |u|+4 ≤ |t|+4 by linarith) (by positivity : 0 ≤ |u|+4)
    (by positivity : 0 ≤ |t|+3)
  linarith

theorem zetaContourBound_nonneg (t : ℝ) : 0 ≤ zetaContourBound t := by
  have hA := zetaLocalErrorBudget_ge_one t
  have hL := JacobsthalFormal_ZetaContourMajorantsV224_contourLog_nonneg t
  have hd : 0 < Real.log (6/5 : ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourBound
  positivity

theorem zetaContourBound_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    zetaContourBound u ≤ zetaContourBound t := by
  have hd : 0 < Real.log (6/5 : ℝ) := Real.log_pos (by norm_num)
  have hL := JacobsthalFormal_ZetaContourMajorantsV224_contourLog_mono_abs h
  have hA := zetaLocalErrorBudget_mono_abs h
  unfold zetaContourBound
  exact add_le_add (mul_le_mul (by linarith)
    (div_le_div_of_nonneg_right hL hd.le)
    (div_nonneg (JacobsthalFormal_ZetaContourMajorantsV224_contourLog_nonneg u) hd.le)
    (by have := zetaLocalErrorBudget_ge_one t; linarith))
    (mul_le_mul_of_nonneg_left hL (by norm_num))

theorem zetaContourLeft_ge_half (T : ℝ) : 1/2 ≤ zetaContourLeft T := by
  have := zetaZeroFreeWidth_le T
  unfold zetaContourLeft
  linarith

/-- A quadratic denominator bound valid to the left of one. -/
theorem perronVertical_denominator_norm_lower_half {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    (1+t^2)/4 ≤ ‖perronVertical a t*(perronVertical a t+1)‖ := by
  have hsq : ‖perronVertical a t‖^2 = a^2+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hsq' : ‖perronVertical a t+1‖^2 = (a+1)^2+t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hn : ‖perronVertical a t‖ ≤ ‖perronVertical a t+1‖ := by
    nlinarith [norm_nonneg (perronVertical a t), norm_nonneg (perronVertical a t+1)]
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (perronVertical a t))
  nlinarith [sq_nonneg t, sq_nonneg (a-1/2)]

theorem perronVertical_denominator_norm_lower_height (r t : ℝ) :
    t^2 ≤ ‖perronVertical r t*(perronVertical r t+1)‖ := by
  have h1 : |t| ≤ ‖perronVertical r t‖ := by
    simpa using Complex.abs_im_le_norm (perronVertical r t)
  have h2 : |t| ≤ ‖perronVertical r t+1‖ := by
    simpa using Complex.abs_im_le_norm (perronVertical r t+1)
  rw [norm_mul]
  simpa only [← pow_two, sq_abs] using mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)

/-- The multiplier's numerator norm is exactly the real power. -/
theorem perronComplexMultiplier_exp_norm {x : ℝ} (hx : 0 < x) (r t : ℝ) :
    ‖Complex.exp (perronVertical r t*(Real.log x : ℂ))‖ = x^r := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
  simp [Complex.mul_re, mul_comm]

theorem perronComplexMultiplier_norm_bound_half {x a : ℝ}
    (hx : 0 < x) (ha : 1/2 ≤ a) (t : ℝ) :
    ‖perronComplexMultiplier x (perronVertical a t)‖ ≤ 4*x^a*(1+t^2)⁻¹ := by
  rw [perronComplexMultiplier, norm_div, perronComplexMultiplier_exp_norm hx]
  calc
    _ ≤ x^a/((1+t^2)/4) := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hx.le _) (by positivity) (perronVertical_denominator_norm_lower_half ha t)
    _ = _ := by field_simp <;> ring

theorem perronComplexMultiplier_norm_bound_height {x σ r t : ℝ}
    (hx : 1 ≤ x) (hr : r ≤ σ) (ht : t ≠ 0) :
    ‖perronComplexMultiplier x (perronVertical r t)‖ ≤ x^σ/t^2 := by
  have hx0 : 0 < x := by linarith
  rw [perronComplexMultiplier, norm_div, perronComplexMultiplier_exp_norm hx0]
  calc
    _ ≤ x^r/t^2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (sq_pos_of_ne_zero ht)
      (perronVertical_denominator_norm_lower_height r t)
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hr) (sq_nonneg t)

/-- Distance from the pole along the shifted vertical side. -/
theorem zetaContourLeft_pole_distance (T t : ℝ) :
    zetaZeroFreeWidth T/4 ≤ ‖perronVertical (zetaContourLeft T) t-1‖ := by
  have h := Complex.abs_re_le_norm (perronVertical (zetaContourLeft T) t-1)
  simp only [Complex.sub_re, perronVertical_re, Complex.one_re] at h
  rw [abs_of_nonpos (by have := zetaContourLeft_lt_one T; linarith)] at h
  unfold zetaContourLeft at h ⊢
  linarith

theorem zetaNegativeLogDerivative_left_bound {T t : ℝ} (ht : |t| ≤ |T|) :
    ‖zetaNegativeLogDerivative (perronVertical (zetaContourLeft T) t)‖ ≤
      4000*zetaLocalErrorBudget T+zetaContourBound T := by
  have hw := zetaZeroFreeWidth_pos T
  have hdist := zetaContourLeft_pole_distance T t
  have hne : perronVertical (zetaContourLeft T) t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    linarith
  have hs : 1-zetaZeroFreeWidth t/4 ≤ zetaContourLeft T := by
    have := zetaZeroFreeWidth_antitone_abs ht
    unfold zetaContourLeft
    linarith
  have hb := zetaNegativeLogDerivative_contour_bound hne (by simpa using hs)
    (by simp only [perronVertical_re]; have := zetaContourLeft_lt_one T; linarith)
  simp only [perronVertical_im] at hb
  have hi := one_div_le_one_div_of_le (show 0 < zetaZeroFreeWidth T/4 by positivity) hdist
  have he : 1/(zetaZeroFreeWidth T/4) = 4000*zetaLocalErrorBudget T := by
    have hn : zetaLocalErrorBudget T ≠ 0 := by have := zetaLocalErrorBudget_ge_one T; linarith
    unfold zetaZeroFreeWidth
    field_simp; ring
  rw [he] at hi
  exact hb.trans (add_le_add hi (zetaContourBound_mono_abs ht))

theorem zetaNegativeLogDerivative_horizontal_bound {σ T r t : ℝ}
    (hσ : σ ≤ 2) (hT : 0 < T) (hr : r ∈ Icc (zetaContourLeft T) σ)
    (ht : |t| = T) :
    ‖zetaNegativeLogDerivative (perronVertical r t)‖ ≤ 1/T+zetaContourBound T := by
  have hd : T ≤ ‖perronVertical r t-1‖ := by
    have := Complex.abs_im_le_norm (perronVertical r t-1)
    simpa [ht] using this
  have hne : perronVertical r t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hd
    linarith
  have hstrip : 1-zetaZeroFreeWidth t/4 ≤ r := by
    have hw := zetaZeroFreeWidth_antitone_abs (show |t| ≤ |T| by rw [ht, abs_of_pos hT])
    have hh := hr.1
    unfold zetaContourLeft at hh
    linarith
  have hb := zetaNegativeLogDerivative_contour_bound hne (by simpa using hstrip)
    (by simpa using hr.2.trans hσ)
  simp only [perronVertical_im] at hb
  exact hb.trans (add_le_add (one_div_le_one_div_of_le hT hd)
    (zetaContourBound_mono_abs (by rw [ht, abs_of_pos hT])))

theorem zetaPerronFunction_left_majorant {x T t : ℝ}
    (hx : 0 < x) (ht : |t| ≤ |T|) :
    ‖zetaPerronFunction x (perronVertical (zetaContourLeft T) t)‖ ≤
      (4*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T))*(1+t^2)⁻¹ := by
  rw [zetaPerronFunction, norm_mul]
  have h := mul_le_mul (zetaNegativeLogDerivative_left_bound ht)
    (perronComplexMultiplier_norm_bound_half hx (zetaContourLeft_ge_half T) t)
    (norm_nonneg _) (by have := zetaLocalErrorBudget_ge_one T; have := zetaContourBound_nonneg T; positivity)
  exact h.trans_eq (by ring)

theorem zetaPerronFunction_horizontal_majorant {x σ T r t : ℝ}
    (hx : 1 ≤ x) (hσ : σ ≤ 2) (hT : 0 < T)
    (hr : r ∈ Icc (zetaContourLeft T) σ) (ht : |t| = T) :
    ‖zetaPerronFunction x (perronVertical r t)‖ ≤ x^σ*(1/T+zetaContourBound T)/T^2 := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; linarith
  have ht2 : t^2 = T^2 := by nlinarith [sq_abs t]
  rw [zetaPerronFunction, norm_mul]
  have h := mul_le_mul (zetaNegativeLogDerivative_horizontal_bound hσ hT hr ht)
    (perronComplexMultiplier_norm_bound_height hx hr.2 ht0)
    (norm_nonneg _) (by have := zetaContourBound_nonneg T; positivity)
  rw [ht2] at h
  exact h.trans_eq (by ring)

end
end JacobsthalFormal

end


section


/-! Numerical bounds for both remaining contour terms and for the actual
finite smoothed Mangoldt sum. No contour estimate is supplied as a premise. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- The finite vertical segment is bounded by the full quadratic mass pi. -/
theorem perronFiniteIntegral_norm_of_quadratic_bound {f : ℝ → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖∫ t in -T..T, f t‖ ≤ C*Real.pi := by
  have hTT : -T ≤ T := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := f) (a := -T) (b := T) (g := fun t : ℝ => C*(1+t^2)⁻¹)
    hTT (Filter.Eventually.of_forall (fun t ht => hb t ⟨ht.1.le, ht.2⟩))
    ((integrable_inv_one_add_sq.const_mul C).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.arctan_lt_pi_div_two T]) hC)

/-- An explicit bound on the actual normalized shifted vertical integral. -/
theorem zetaSmoothedPerronTruncated_left_bound {x T : ℝ}
    (hx : 0 < x) (hT : 0 ≤ T) :
    ‖zetaSmoothedPerronTruncated (zetaContourLeft T) x T‖ ≤
      2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) := by
  have hC : 0 ≤ 4*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) := by
    have := zetaContourBound_nonneg T
    have := zetaLocalErrorBudget_ge_one T
    have := Real.rpow_nonneg hx.le (zetaContourLeft T)
    positivity
  have hb := perronFiniteIntegral_norm_of_quadratic_bound hC hT
    (fun t ht => zetaPerronFunction_left_majorant hx
      ((abs_le.mpr ht).trans (le_abs_self T)))
  unfold zetaSmoothedPerronTruncated
  simp_rw [← zetaPerronFunction_vertical]
  rw [norm_mul]
  have hn : ‖((2*Real.pi : ℝ)⁻¹ : ℂ)‖ = (2*Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  calc
    _ ≤ (2*Real.pi)⁻¹*((4*x^(zetaContourLeft T)*
        (4000*zetaLocalErrorBudget T+zetaContourBound T))*Real.pi) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp <;> ring

/-- The length of a horizontal side times its explicit uniform majorant. -/
theorem zetaPerronFunction_horizontal_integral_bound {x σ T t : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) (ht : |t| = T) :
    ‖∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r t)‖ ≤
      (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/T^2 := by
  have hab : zetaContourLeft T ≤ σ := (zetaContourLeft_lt_one T).le.trans hσ.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := zetaContourLeft T) (b := σ)
    (f := fun r => zetaPerronFunction x (perronVertical r t))
    (C := x^σ*(1/T+zetaContourBound T)/T^2) (by
      intro r hr
      rw [uIoc_of_le hab] at hr
      exact zetaPerronFunction_horizontal_majorant hx hσ2 hT ⟨hr.1.le, hr.2⟩ ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h.trans_eq (by ring)

/-- Both horizontal sides are included, with the Perron normalization. -/
theorem zetaPerronHorizontalCorrection_norm_bound {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    ‖zetaPerronHorizontalCorrection σ x T‖ ≤
      (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/(Real.pi*T^2) := by
  have hb := zetaPerronFunction_horizontal_integral_bound hx hσ hσ2 hT
    (show |-T| = T by rw [abs_neg, abs_of_pos hT])
  have ht := zetaPerronFunction_horizontal_integral_bound hx hσ hσ2 hT (abs_of_pos hT)
  unfold zetaPerronHorizontalCorrection
  rw [norm_mul]
  have hn : ‖Complex.I/(2*(Real.pi : ℂ))‖ = (2*Real.pi)⁻¹ := by
    rw [norm_div, Complex.norm_I, norm_mul]
    norm_num [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
  rw [hn]
  have hsub := norm_sub_le
    (∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T)))
    (∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T))
  calc
    _ ≤ (2*Real.pi)⁻¹*(2*((σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/T^2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp <;> ring

/-- A fully explicit error budget with free finite-height contour parameters. -/
def smoothedMangoldtContourError (σ x T : ℝ) : ℝ :=
  2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) +
    (σ-zetaContourLeft T)*x^σ*(1/T+zetaContourBound T)/(Real.pi*T^2) +
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T)

/-- All contour terms in the smoothed prime-sum error now have numerical bounds. -/
theorem smoothedMangoldtSum_explicit_contour_error {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ)-(x : ℂ)/2‖ ≤ smoothedMangoldtContourError σ x T := by
  have hx0 : 0 < x := by linarith
  exact (smoothedMangoldtSum_contour_error_bound hx0 hσ hT).trans
    (add_le_add (add_le_add (zetaSmoothedPerronTruncated_left_bound hx0 hT.le)
      (zetaPerronHorizontalCorrection_norm_bound hx hσ hσ2 hT)) le_rfl)

/-- Real-valued arithmetic form of the complete numerical contour estimate. -/
theorem smoothedMangoldtSum_abs_error {x σ T : ℝ}
    (hx : 1 ≤ x) (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) :
    |smoothedMangoldtSum x-x/2| ≤ smoothedMangoldtContourError σ x T := by
  have h := smoothedMangoldtSum_explicit_contour_error hx hσ hσ2 hT
  have he : (smoothedMangoldtSum x : ℂ)-(x : ℂ)/2 = ((smoothedMangoldtSum x-x/2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end
end JacobsthalFormal

end


section


/-! Choosing the right Perron abscissa gives a numerical relative error with
only the contour height left free. The exponentially small left-side factor
is displayed explicitly; no asymptotic rate is assumed. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def smoothedPerronAbscissa (x : ℝ) : ℝ := 1+(Real.log x)⁻¹

theorem smoothedPerronAbscissa_range {x : ℝ} (hx : Real.exp 1 ≤ x) :
    1 < smoothedPerronAbscissa x ∧ smoothedPerronAbscissa x ≤ 2 := by
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hl0 : 0 < Real.log x := by linarith
  have hi : (Real.log x)⁻¹ ≤ 1 := (inv_le_one₀ hl0).mpr hl
  have hip := inv_pos.mpr hl0
  unfold smoothedPerronAbscissa
  constructor <;> linarith

theorem rpow_smoothedPerronAbscissa {x : ℝ} (hx : Real.exp 1 ≤ x) :
    x^(smoothedPerronAbscissa x) = x*Real.exp 1 := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hln : Real.log x ≠ 0 := by linarith
  rw [smoothedPerronAbscissa, Real.rpow_add hx0, Real.rpow_one,
    Real.rpow_def_of_pos hx0, mul_inv_cancel₀ hln]

theorem rpow_zetaContourLeft {x : ℝ} (hx : 0 < x) (T : ℝ) :
    x^(zetaContourLeft T) = x*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T)) := by
  rw [Real.rpow_def_of_pos hx]
  conv_rhs => rw [← Real.exp_log hx, ← Real.exp_add]
  simp only [Real.log_exp]
  congr 1
  unfold zetaContourLeft zetaZeroFreeWidth
  ring

/-- The error after choosing sigma=1+1/log x. The height T is still free. -/
def smoothedMangoldtRelativeError (x T : ℝ) : ℝ :=
  2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T))*
      (4000*zetaLocalErrorBudget T+zetaContourBound T) +
    2*Real.exp 1*(1/T+zetaContourBound T)/(Real.pi*T^2) +
      6*Real.exp 1*(Real.log x)^2/(Real.pi*T)

/-- The fully explicit contour error is bounded at a concrete right abscissa. -/
theorem smoothedMangoldtContourError_chosen_abscissa {x T : ℝ}
    (hx : Real.exp 1 ≤ x) (hT : 0 < T) :
    smoothedMangoldtContourError (smoothedPerronAbscissa x) x T ≤
      x*smoothedMangoldtRelativeError x T := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hs := smoothedPerronAbscissa_range hx
  have hB : 0 ≤ 1/T+zetaContourBound T := by
    have := zetaContourBound_nonneg T
    positivity
  have hpow : 0 ≤ x^(smoothedPerronAbscissa x) := Real.rpow_nonneg hx0.le _
  have hwidth : smoothedPerronAbscissa x-zetaContourLeft T ≤ 2 := by
    have := zetaContourLeft_pos T
    linarith [hs.2]
  have hhorizontal :
      (smoothedPerronAbscissa x-zetaContourLeft T)*x^(smoothedPerronAbscissa x)*
        (1/T+zetaContourBound T)/(Real.pi*T^2) ≤
      x*(2*Real.exp 1*(1/T+zetaContourBound T)/(Real.pi*T^2)) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwidth hpow) hB)
      (show 0 ≤ Real.pi*T^2 by positivity)
    exact h.trans_eq (by rw [rpow_smoothedPerronAbscissa hx]; ring)
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hln : Real.log x ≠ 0 := by linarith
  have htrunceq : (2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x))/
      ((smoothedPerronAbscissa x-1)^2*Real.pi*T) =
      2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x)*(Real.log x)^2/(Real.pi*T) := by
    unfold smoothedPerronAbscissa
    field_simp [hln] <;> ring
  have htrunc : (2*(smoothedPerronAbscissa x+1)*x^(smoothedPerronAbscissa x))/
      ((smoothedPerronAbscissa x-1)^2*Real.pi*T) ≤
      x*(6*Real.exp 1*(Real.log x)^2/(Real.pi*T)) := by
    rw [htrunceq]
    have hnum : 2*(smoothedPerronAbscissa x+1) ≤ 6 := by linarith [hs.2]
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hpow) (sq_nonneg (Real.log x)))
      (show 0 ≤ Real.pi*T by positivity)
    exact h.trans_eq (by rw [rpow_smoothedPerronAbscissa hx]; ring)
  have hleft : 2*x^(zetaContourLeft T)*(4000*zetaLocalErrorBudget T+zetaContourBound T) =
      x*(2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget T))*
        (4000*zetaLocalErrorBudget T+zetaContourBound T)) := by
    rw [rpow_zetaContourLeft hx0]
    ring
  unfold smoothedMangoldtContourError smoothedMangoldtRelativeError
  rw [hleft]
  nlinarith

/-- An unconditional numerical relative estimate for the finite arithmetic sum. -/
theorem smoothedMangoldtSum_relative_error {x T : ℝ}
    (hx : Real.exp 1 ≤ x) (hT : 0 < T) :
    |smoothedMangoldtSum x/x-1/2| ≤ smoothedMangoldtRelativeError x T := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hx
  have hs := smoothedPerronAbscissa_range hx
  have hb := (smoothedMangoldtSum_abs_error hx1 hs.1 hs.2 hT).trans
    (smoothedMangoldtContourError_chosen_abscissa hx hT)
  have he : smoothedMangoldtSum x/x-1/2 = (smoothedMangoldtSum x-x/2)/x := by
    apply (eq_div_iff (ne_of_gt hx0)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hx0)]
    ring
  rw [he, abs_div, abs_of_pos hx0]
  exact (div_le_iff₀ hx0).mpr (by simpa only [mul_comm] using hb)

end
end JacobsthalFormal

end


section


/-! Explicit linear and quadratic growth constants for the contour bounds
at exponential heights. All constants below are fixed numerical expressions. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def zetaContourLogConstant : ℝ := Real.log 122+2

def zetaContourLinearConstant : ℝ :=
  1+zetaLocalRemainderCoefficient*zetaContourLogConstant

def zetaContourQuadraticConstant : ℝ :=
  (4000*zetaContourLinearConstant+4)*zetaContourLogConstant/Real.log (6/5)+
    1216*zetaContourLogConstant

theorem zetaContourLogConstant_pos : 0 < zetaContourLogConstant := by
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 122)
  unfold zetaContourLogConstant
  linarith

theorem zetaContourLinearConstant_ge_one : 1 ≤ zetaContourLinearConstant := by
  have := mul_nonneg zetaLocalRemainderCoefficient_pos.le zetaContourLogConstant_pos.le
  unfold zetaContourLinearConstant
  linarith

theorem zetaContourQuadraticConstant_pos : 0 < zetaContourQuadraticConstant := by
  have := zetaContourLinearConstant_ge_one
  have := zetaContourLogConstant_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourQuadraticConstant
  positivity

/-- The logarithmic height scale is at most a fixed constant times u. -/
theorem zetaContour_log_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    Real.log (2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4))) ≤ zetaContourLogConstant*u := by
  have hT : 1 ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hT2 : Real.exp u ≤ (Real.exp u)^2 := by nlinarith [sq_nonneg (Real.exp u-1)]
  have hp : 2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4)) ≤ 122*(Real.exp u)^2 := by
    rw [abs_of_pos (Real.exp_pos u)]
    nlinarith
  have h := Real.log_le_log (by positivity :
    (0:ℝ) < 2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4))) hp
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (Real.exp_ne_zero _)),
    Real.log_pow, Real.log_exp] at h
  have hn := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 122)
  have hm := mul_le_mul_of_nonneg_left hu hn
  unfold zetaContourLogConstant
  norm_num at h
  rw [abs_of_pos (Real.exp_pos u)]
  nlinarith

/-- The actual zero-free-strip budget has explicit linear growth in log height. -/
theorem zetaLocalErrorBudget_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    zetaLocalErrorBudget (Real.exp u) ≤ zetaContourLinearConstant*u := by
  have h := mul_le_mul_of_nonneg_left (zetaContour_log_exp_bound hu)
    zetaLocalRemainderCoefficient_pos.le
  unfold zetaLocalErrorBudget zetaContourLinearConstant
  nlinarith

/-- The actual logarithmic-derivative contour bound has quadratic growth. -/
theorem zetaContourBound_exp_bound {u : ℝ} (hu : 1 ≤ u) :
    zetaContourBound (Real.exp u) ≤ zetaContourQuadraticConstant*u^2 := by
  let L : ℝ := Real.log (2*(1+3*(|Real.exp u|+3)*(|Real.exp u|+4)))
  have hL : L ≤ zetaContourLogConstant*u := zetaContour_log_exp_bound hu
  have hLn : 0 ≤ L := (zetaLocalLogScale_pos (Real.exp u)).le
  have hA := zetaLocalErrorBudget_exp_bound hu
  have hCn := zetaContourLinearConstant_ge_one
  have hBn := zetaContourLogConstant_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  have h1 : 4000*zetaLocalErrorBudget (Real.exp u)+4 ≤
      (4000*zetaContourLinearConstant+4)*u := by nlinarith
  have h2 : L/Real.log (6/5) ≤ zetaContourLogConstant*u/Real.log (6/5) :=
    div_le_div_of_nonneg_right hL hd.le
  have hm := mul_le_mul h1 h2 (div_nonneg hLn hd.le)
    (by positivity : 0 ≤ (4000*zetaContourLinearConstant+4)*u)
  have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have h3 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 1216*zetaContourLogConstant by positivity)
  have h4 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 1216 by norm_num)
  change (4000*zetaLocalErrorBudget (Real.exp u)+4)*(L/Real.log (6/5))+1216*L ≤ _
  calc
    _ ≤ (4000*zetaContourLinearConstant+4)*u*(zetaContourLogConstant*u/Real.log (6/5))+
        1216*zetaContourLogConstant*u^2 := add_le_add hm (by nlinarith [h3,h4])
    _ = _ := by unfold zetaContourQuadraticConstant; ring

end
end JacobsthalFormal

end


section


/-! A concrete exponential-square-root height choice and a fully explicit
decaying bound for the relative smoothed Mangoldt error. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def smoothedMangoldtDecayCoefficient : ℝ :=
  2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant)+
    2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi+6*Real.exp 1/Real.pi

def smoothedMangoldtContourHeight (x : ℝ) : ℝ := Real.exp (Real.sqrt (Real.log x))

def smoothedMangoldtDecayBound (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficient*(Real.log x)^2*
    Real.exp (-Real.sqrt (Real.log x)/(4000*zetaContourLinearConstant))

theorem smoothedMangoldtDecayCoefficient_pos : 0 < smoothedMangoldtDecayCoefficient := by
  have := zetaContourLinearConstant_ge_one
  have := zetaContourQuadraticConstant_pos
  unfold smoothedMangoldtDecayCoefficient
  positivity

theorem smoothedMangoldtContourHeight_pos (x : ℝ) : 0 < smoothedMangoldtContourHeight x :=
  Real.exp_pos _

theorem smoothedMangoldtDecayBound_nonneg (x : ℝ) : 0 ≤ smoothedMangoldtDecayBound x := by
  have := smoothedMangoldtDecayCoefficient_pos
  unfold smoothedMangoldtDecayBound
  positivity

/-- Combining all three contour contributions at height exp u. -/
theorem smoothedMangoldtRelativeError_exp_height {x u : ℝ}
    (hu : 1 ≤ u) (hx : Real.log x = u^2) :
    smoothedMangoldtRelativeError x (Real.exp u) ≤
      smoothedMangoldtDecayCoefficient*u^4*Real.exp (-u/(4000*zetaContourLinearConstant)) := by
  have hC := zetaContourLinearConstant_ge_one
  have hD := zetaContourQuadraticConstant_pos
  have hA := zetaLocalErrorBudget_exp_bound hu
  have hQ := zetaContourBound_exp_bound hu
  have hAn := zetaLocalErrorBudget_ge_one (Real.exp u)
  have hu0 : 0 ≤ u := by linarith
  have hu2 : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have huu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have hu24 : u^2 ≤ u^4 := by nlinarith [sq_nonneg (u^2-1)]
  have hT : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hT2 : Real.exp u ≤ (Real.exp u)^2 := by nlinarith [sq_nonneg (Real.exp u-1)]
  have hCn : 0 < 4000*zetaContourLinearConstant := by positivity
  have hAn' : 0 < 4000*zetaLocalErrorBudget (Real.exp u) := by positivity
  have hfrac : u/(4000*zetaContourLinearConstant) ≤
      u^2/(4000*zetaLocalErrorBudget (Real.exp u)) := by
    apply (div_le_div_iff₀ hCn hAn').mpr
    have := mul_le_mul_of_nonneg_left hA hu0
    nlinarith
  have hleftExp : Real.exp (-Real.log x/(4000*zetaLocalErrorBudget (Real.exp u))) ≤
      Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    apply Real.exp_le_exp.mpr
    rw [hx, neg_div, neg_div]
    exact neg_le_neg hfrac
  have hbudget : 4000*zetaLocalErrorBudget (Real.exp u)+zetaContourBound (Real.exp u) ≤
      (4000*zetaContourLinearConstant+zetaContourQuadraticConstant)*u^2 := by
    have := mul_le_mul_of_nonneg_left huu2 (show 0 ≤ zetaContourLinearConstant by linarith)
    nlinarith
  have hleft : 2*Real.exp (-Real.log x/(4000*zetaLocalErrorBudget (Real.exp u)))*
      (4000*zetaLocalErrorBudget (Real.exp u)+zetaContourBound (Real.exp u)) ≤
      (2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant))*u^4*
        Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hleftExp (by norm_num)) hbudget
      (by have := zetaContourBound_nonneg (Real.exp u); positivity)
      (by positivity : 0 ≤ 2*Real.exp (-u/(4000*zetaContourLinearConstant)))
    have hp := mul_le_mul_of_nonneg_left hu24
      (show 0 ≤ 2*(4000*zetaContourLinearConstant+zetaContourQuadraticConstant)*
        Real.exp (-u/(4000*zetaContourLinearConstant)) by positivity)
    nlinarith only [hprod, hp]
  have hunit : u/(4000*zetaContourLinearConstant) ≤ u := by
    apply (div_le_iff₀ hCn).mpr
    nlinarith [mul_le_mul_of_nonneg_left hC hu0]
  have hinv : (Real.exp u)⁻¹ ≤ Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg hunit
  have hinv2 : ((Real.exp u)^2)⁻¹ ≤ Real.exp (-u/(4000*zetaContourLinearConstant)) :=
    ((inv_le_inv₀ (by positivity : 0 < (Real.exp u)^2) (Real.exp_pos u)).mpr hT2).trans hinv
  have hhorizontalNumerator : 1/Real.exp u+zetaContourBound (Real.exp u) ≤
      (1+zetaContourQuadraticConstant)*u^2 := by
    have hi : 1/Real.exp u ≤ 1 := (one_div_le_one_div_of_le (by norm_num) hT).trans_eq (by norm_num)
    nlinarith
  have hhorizontal : 2*Real.exp 1*(1/Real.exp u+zetaContourBound (Real.exp u))/
      (Real.pi*(Real.exp u)^2) ≤
      (2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi)*u^4*
        Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hprod := mul_le_mul hhorizontalNumerator hinv2 (inv_nonneg.mpr (sq_nonneg _))
      (by positivity : 0 ≤ (1+zetaContourQuadraticConstant)*u^2)
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*Real.exp 1/Real.pi by positivity)
    have hp := mul_le_mul_of_nonneg_left hu24
      (show 0 ≤ (2*Real.exp 1*(1+zetaContourQuadraticConstant)/Real.pi)*
        Real.exp (-u/(4000*zetaContourLinearConstant)) by positivity)
    simp only [div_eq_mul_inv, mul_inv_rev] at hm hp ⊢
    nlinarith only [hm, hp]
  have htrunc : 6*Real.exp 1*(Real.log x)^2/(Real.pi*Real.exp u) ≤
      (6*Real.exp 1/Real.pi)*u^4*Real.exp (-u/(4000*zetaContourLinearConstant)) := by
    have hm := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ (6*Real.exp 1/Real.pi)*u^4 by positivity)
    rw [hx]
    simp only [div_eq_mul_inv, mul_inv_rev] at hm ⊢
    nlinarith only [hm]
  unfold smoothedMangoldtRelativeError smoothedMangoldtDecayCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev] at hleft hhorizontal htrunc ⊢
  nlinarith only [hleft, hhorizontal, htrunc]

/-- The chosen height yields a completely numerical decay bound for x>=e. -/
theorem smoothedMangoldtRelativeError_chosen_height {x : ℝ} (hx : Real.exp 1 ≤ x) :
    smoothedMangoldtRelativeError x (smoothedMangoldtContourHeight x) ≤
      smoothedMangoldtDecayBound x := by
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hu : 1 ≤ Real.sqrt (Real.log x) := by
    have := Real.sqrt_le_sqrt hl
    simpa using this
  have hs : (Real.sqrt (Real.log x))^2 = Real.log x := Real.sq_sqrt (by linarith)
  have h := smoothedMangoldtRelativeError_exp_height hu hs.symm
  have h4 : (Real.sqrt (Real.log x))^4 = (Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x)]
  simpa only [smoothedMangoldtContourHeight, smoothedMangoldtDecayBound, h4] using h

/-- An explicit unconditional exponentially decaying error for the arithmetic sum. -/
theorem smoothedMangoldtSum_decay_bound {x : ℝ} (hx : Real.exp 1 ≤ x) :
    |smoothedMangoldtSum x/x-1/2| ≤ smoothedMangoldtDecayBound x :=
  (smoothedMangoldtSum_relative_error hx (smoothedMangoldtContourHeight_pos x)).trans
    (smoothedMangoldtRelativeError_chosen_height hx)

end
end JacobsthalFormal

end


section


/-! Decay of the explicit numerical error and the resulting limit for the
actual finite smoothed Mangoldt sum. Unsmoothing is a separate next step. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

private theorem JacobsthalFormal_SmoothedMangoldtAsymptoticV224_sqrt_tendsto_top : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  exact (le_abs_self b).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx)

/-- The explicit exponential-square-root error tends to zero. -/
theorem smoothedMangoldtDecayBound_tendsto_zero :
    Tendsto smoothedMangoldtDecayBound atTop (𝓝 0) := by
  let k : ℝ := 4000*zetaContourLinearConstant
  have hk : 0 < k := by have := zetaContourLinearConstant_ge_one; dsimp [k]; positivity
  have hu : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    JacobsthalFormal_SmoothedMangoldtAsymptoticV224_sqrt_tendsto_top.comp Real.tendsto_log_atTop
  have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (hu.atTop_div_const hk)
  have h := hp.const_mul (smoothedMangoldtDecayCoefficient*k^4)
  have hzero : Tendsto (fun x : ℝ => (smoothedMangoldtDecayCoefficient*k^4)*
      ((Real.sqrt (Real.log x)/k)^4*Real.exp (-(Real.sqrt (Real.log x)/k)))) atTop (𝓝 0) := by
    simpa using h
  apply hzero.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hs := Real.sq_sqrt (Real.log_nonneg hx)
  have h4 : (Real.sqrt (Real.log x))^4 = (Real.log x)^2 := by nlinarith
  have he : k^4*(Real.sqrt (Real.log x)/k)^4 = (Real.log x)^2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hk)), h4]
  change (smoothedMangoldtDecayCoefficient*k^4)*
    ((Real.sqrt (Real.log x)/k)^4*Real.exp (-(Real.sqrt (Real.log x)/k))) = _
  unfold smoothedMangoldtDecayBound
  change _ = smoothedMangoldtDecayCoefficient*(Real.log x)^2*Real.exp (-Real.sqrt (Real.log x)/k)
  rw [neg_div]
  calc
    _ = smoothedMangoldtDecayCoefficient*(k^4*(Real.sqrt (Real.log x)/k)^4)*
        Real.exp (-(Real.sqrt (Real.log x)/k)) := by ring
    _ = _ := by rw [he]

/-- The actual smoothed Mangoldt sum has main term x/2. -/
theorem smoothedMangoldtSum_div_tendsto_half :
    Tendsto (fun x : ℝ => smoothedMangoldtSum x/x) atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
    smoothedMangoldtDecayBound_tendsto_zero
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  exact smoothedMangoldtSum_decay_bound hx

end
end JacobsthalFormal

end


section


/-! Exact finite-sum unsmoothing inequalities, including nonintegral endpoints. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def mangoldtSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n

def integratedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*(x-(n:ℝ))

theorem mangoldtSummatory_nonneg (x : ℝ) : 0 ≤ mangoldtSummatory x :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem mangoldtSummatory_mono : Monotone mangoldtSummatory := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
  intro n _ _
  exact ArithmeticFunction.vonMangoldt_nonneg

/-- The finite integrated sum is exactly x times the established smoothed sum. -/
theorem integratedMangoldtSum_eq_mul_smoothed {x : ℝ} (hx : 0 < x) :
    integratedMangoldtSum x = x*smoothedMangoldtSum x := by
  unfold integratedMangoldtSum smoothedMangoldtSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  field_simp

/-- New terms at the right endpoint are nonnegative. -/
theorem integratedMangoldtSum_secant_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x)*mangoldtSummatory x ≤ integratedMangoldtSum y-integratedMangoldtSum x := by
  have hsub : Finset.range (⌊x⌋₊+1) ⊆ Finset.range (⌊y⌋₊+1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n*(y-(n:ℝ))) hsub (by
      intro n hn _
      have hny : (n:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hny))
  have he : (∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*(y-(n:ℝ))) =
      integratedMangoldtSum x+(y-x)*mangoldtSummatory x := by
    unfold integratedMangoldtSum mangoldtSummatory
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he] at hsum
  change _ ≤ integratedMangoldtSum y at hsum
  linarith

/-- Extending the left endpoint sum contributes only nonpositive terms. -/
theorem integratedMangoldtSum_secant_upper {x y : ℝ} (hxy : x ≤ y) :
    integratedMangoldtSum y-integratedMangoldtSum x ≤ (y-x)*mangoldtSummatory y := by
  have hsub : Finset.range (⌊x⌋₊+1) ⊆ Finset.range (⌊y⌋₊+1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) hsub (by
      intro n _ hn
      have hn' : ⌊x⌋₊ < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (sub_nonneg.mpr (Nat.lt_of_floor_lt hn').le))
  have he0 : (∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) =
      -integratedMangoldtSum x := by
    unfold integratedMangoldtSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have he1 : (∑ n ∈ Finset.range (⌊y⌋₊+1), ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) =
      (y-x)*mangoldtSummatory y-integratedMangoldtSum y := by
    unfold integratedMangoldtSum mangoldtSummatory
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he0, he1] at hsum
  linarith

/-- Exact finite-difference sandwich for the actual unsmoothed Mangoldt sum. -/
theorem mangoldtSummatory_secant_bounds {x h : ℝ} (hh : 0 < h) (hhx : h < x) :
    (integratedMangoldtSum x-integratedMangoldtSum (x-h))/h ≤ mangoldtSummatory x ∧
    mangoldtSummatory x ≤ (integratedMangoldtSum (x+h)-integratedMangoldtSum x)/h := by
  have hl := integratedMangoldtSum_secant_upper (show x-h ≤ x by linarith)
  have hu := integratedMangoldtSum_secant_lower (show 0 ≤ x by linarith) (show x ≤ x+h by linarith)
  constructor
  · apply (div_le_iff₀ hh).mpr
    nlinarith only [hl]
  · apply (le_div_iff₀ hh).mpr
    nlinarith only [hu]

end
end JacobsthalFormal

end


section


/-! Explicit unsmoothed Mangoldt error bounds obtained from the actual
smoothed estimate at three nearby points. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

/-- The error in the integrated finite sum, with its quadratic main term. -/
theorem integratedMangoldtSum_error {x : ℝ} (hx : Real.exp 1 ≤ x) :
    |integratedMangoldtSum x-x^2/2| ≤ x^2*smoothedMangoldtDecayBound x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have he : integratedMangoldtSum x-x^2/2 = x^2*(smoothedMangoldtSum x/x-1/2) := by
    rw [integratedMangoldtSum_eq_mul_smoothed hx0]
    field_simp <;> ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_left (smoothedMangoldtSum_decay_bound hx) (sq_nonneg x)

/-- Separate lower and upper unsmoothed estimates, retaining nearby errors. -/
theorem mangoldtSummatory_unsmoothed_bounds {x h : ℝ}
    (hh : 0 < h) (hx : Real.exp 1 ≤ x-h) :
    x-h/2-(x^2*smoothedMangoldtDecayBound x+(x-h)^2*smoothedMangoldtDecayBound (x-h))/h ≤
        mangoldtSummatory x ∧
    mangoldtSummatory x ≤ x+h/2+
      ((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x)/h := by
  have hx0 : 0 < x-h := (Real.exp_pos 1).trans_le hx
  have hxe : Real.exp 1 ≤ x := by linarith
  have hxpe : Real.exp 1 ≤ x+h := by linarith
  have hsec := mangoldtSummatory_secant_bounds hh (by linarith : h < x)
  have hsL := (div_le_iff₀ hh).mp hsec.1
  have hsU := (le_div_iff₀ hh).mp hsec.2
  have he0 := abs_le.mp (integratedMangoldtSum_error hxe)
  have heL := abs_le.mp (integratedMangoldtSum_error hx)
  have heU := abs_le.mp (integratedMangoldtSum_error hxpe)
  constructor
  · have he : x-h/2-(x^2*smoothedMangoldtDecayBound x+
        (x-h)^2*smoothedMangoldtDecayBound (x-h))/h =
        (h*x-h^2/2-(x^2*smoothedMangoldtDecayBound x+
          (x-h)^2*smoothedMangoldtDecayBound (x-h)))/h := by
      field_simp <;> ring
    rw [he]
    apply (div_le_iff₀ hh).mpr
    nlinarith only [hsL, he0.1, heL.2]
  · have he : x+h/2+((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x)/h =
        (h*x+h^2/2+((x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x))/h := by
      field_simp <;> ring
    rw [he]
    apply (le_div_iff₀ hh).mpr
    nlinarith only [hsU, heU.2, he0.1]

/-- An explicit two-parameter error for the actual unsmoothed sum. -/
def mangoldtUnsmoothingError (x h : ℝ) : ℝ :=
  h/(2*x)+((x-h)^2*smoothedMangoldtDecayBound (x-h)+
    2*x^2*smoothedMangoldtDecayBound x+(x+h)^2*smoothedMangoldtDecayBound (x+h))/(h*x)

/-- No assumed prime-sum estimate occurs in this quantitative unsmoothing result. -/
theorem mangoldtSummatory_relative_error {x h : ℝ}
    (hh : 0 < h) (hx : Real.exp 1 ≤ x-h) :
    |mangoldtSummatory x/x-1| ≤ mangoldtUnsmoothingError x h := by
  have hx0 : 0 < x := by have := (Real.exp_pos 1).trans_le hx; linarith
  let L := x^2*smoothedMangoldtDecayBound x+(x-h)^2*smoothedMangoldtDecayBound (x-h)
  let U := (x+h)^2*smoothedMangoldtDecayBound (x+h)+x^2*smoothedMangoldtDecayBound x
  have hLn : 0 ≤ L := add_nonneg
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
  have hUn : 0 ≤ U := add_nonneg
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
    (mul_nonneg (sq_nonneg _) (smoothedMangoldtDecayBound_nonneg _))
  have hb := mangoldtSummatory_unsmoothed_bounds hh hx
  change x-h/2-L/h ≤ mangoldtSummatory x ∧ mangoldtSummatory x ≤ x+h/2+U/h at hb
  have hL := div_le_div_of_nonneg_right (show L ≤ L+U by linarith) hh.le
  have hU := div_le_div_of_nonneg_right (show U ≤ L+U by linarith) hh.le
  have ha : |mangoldtSummatory x-x| ≤ h/2+(L+U)/h := by
    apply abs_le.mpr
    constructor <;> linarith [hb.1, hb.2]
  have he : mangoldtSummatory x/x-1 = (mangoldtSummatory x-x)/x := by
    apply (eq_div_iff (ne_of_gt hx0)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hx0)]
    ring
  rw [he, abs_div, abs_of_pos hx0]
  exact (div_le_div_of_nonneg_right ha hx0.le).trans_eq (by
    dsimp [mangoldtUnsmoothingError, L, U]
    field_simp
    ring)

end
end JacobsthalFormal

end


section


/-! Proportional finite differences yield the actual unsmoothed Mangoldt
asymptotic, while retaining an explicit finite-x error inequality. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

/-- The decaying part of the error for the finite difference h=theta*x. -/
def mangoldtProportionalError (θ x : ℝ) : ℝ :=
  ((1-θ)^2*smoothedMangoldtDecayBound ((1-θ)*x)+2*smoothedMangoldtDecayBound x+
    (1+θ)^2*smoothedMangoldtDecayBound ((1+θ)*x))/θ

/-- An explicit proportional-window estimate for the actual sum. -/
theorem mangoldtSummatory_proportional_error {θ x : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hx : Real.exp 1 ≤ (1-θ)*x) :
    |mangoldtSummatory x/x-1| ≤ θ/2+mangoldtProportionalError θ x := by
  have hx0 : 0 < x := pos_of_mul_pos_right ((Real.exp_pos 1).trans_le hx) (by linarith : 0 ≤ 1-θ)
  have hm : x-θ*x = (1-θ)*x := by ring
  have hp : x+θ*x = (1+θ)*x := by ring
  have hb := mangoldtSummatory_relative_error (mul_pos hθ hx0) (by rwa [hm])
  apply hb.trans_eq
  unfold mangoldtUnsmoothingError mangoldtProportionalError
  rw [hm, hp]
  field_simp <;> ring

/-- For each fixed proportional window, its analytic error tends to zero. -/
theorem mangoldtProportionalError_tendsto_zero {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (mangoldtProportionalError θ) atTop (𝓝 0) := by
  have hm : Tendsto (fun x : ℝ => (1-θ)*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0 < 1-θ)
  have hp : Tendsto (fun x : ℝ => (1+θ)*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0 < 1+θ)
  have h := (((smoothedMangoldtDecayBound_tendsto_zero.comp hm).const_mul ((1-θ)^2)).add
    (smoothedMangoldtDecayBound_tendsto_zero.const_mul 2)).add
    ((smoothedMangoldtDecayBound_tendsto_zero.comp hp).const_mul ((1+θ)^2))
  unfold mangoldtProportionalError
  simpa only [Function.comp_def, mul_zero, zero_add, zero_div]
    using h.div_const θ

/-- The actual unsmoothed Mangoldt sum has main term x. -/
theorem mangoldtSummatory_div_tendsto_one :
    Tendsto (fun x : ℝ => mangoldtSummatory x/x) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let θ : ℝ := min ε (1/2)
  have hθ : 0 < θ := lt_min hε (by norm_num)
  have hθε : θ ≤ ε := min_le_left _ _
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have herr : ∀ᶠ x : ℝ in atTop, mangoldtProportionalError θ x < ε/2 :=
    (mangoldtProportionalError_tendsto_zero hθ hθ1).eventually
      (eventually_lt_nhds (by linarith : (0:ℝ) < ε/2))
  have hscale : Tendsto (fun x : ℝ => (1-θ)*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0 < 1-θ)
  have hxevent : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ (1-θ)*x :=
    hscale.eventually (eventually_ge_atTop (Real.exp 1))
  filter_upwards [herr, hxevent] with x herrx hx
  rw [Real.dist_eq]
  exact (mangoldtSummatory_proportional_error hθ hθ1 hx).trans_lt (by linarith)

end
end JacobsthalFormal

end


section


/-! An explicit common envelope for the smoothed error on a multiplicative
neighborhood, including a proof that the envelope tends to zero. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

def mangoldtLocalEnvelope (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficient*(Real.log (2*x))^2*
    Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))

theorem mangoldtLocalEnvelope_nonneg (x : ℝ) : 0 ≤ mangoldtLocalEnvelope x := by
  have := smoothedMangoldtDecayCoefficient_pos
  unfold mangoldtLocalEnvelope
  positivity

theorem mangoldtLocalEnvelope_pos {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    0 < mangoldtLocalEnvelope x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hl : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have := smoothedMangoldtDecayCoefficient_pos
  unfold mangoldtLocalEnvelope
  positivity

/-- A uniform bound at every nearby real endpoint, not a monotonicity assumption on delta. -/
theorem smoothedMangoldtDecayBound_le_localEnvelope {x y : ℝ}
    (hx : 2*Real.exp 1 ≤ x) (hy0 : x/2 ≤ y) (hy1 : y ≤ 2*x) :
    smoothedMangoldtDecayBound y ≤ mangoldtLocalEnvelope x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx2 : 0 < x/2 := by have := Real.exp_pos 1; linarith
  have hypos : 0 < y := hx2.trans_le hy0
  have hyn : 1 ≤ y := by linarith
  have hl0 := Real.log_le_log hx2 hy0
  have hl1 := Real.log_le_log hypos hy1
  have hln : 0 ≤ Real.log y := Real.log_nonneg hyn
  have hsq : (Real.log y)^2 ≤ (Real.log (2*x))^2 := by nlinarith
  have hC : 0 < 4000*zetaContourLinearConstant := by
    have := zetaContourLinearConstant_ge_one
    positivity
  have hs := Real.sqrt_le_sqrt hl0
  have hexp : Real.exp (-Real.sqrt (Real.log y)/(4000*zetaContourLinearConstant)) ≤
      Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hs) hC.le
  unfold smoothedMangoldtDecayBound mangoldtLocalEnvelope
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq smoothedMangoldtDecayCoefficient_pos.le) hexp
    (Real.exp_pos _).le (mul_nonneg smoothedMangoldtDecayCoefficient_pos.le (sq_nonneg _))

/-- The local envelope is controlled by a constant multiple of the established decay function. -/
theorem mangoldtLocalEnvelope_le_scaled_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtLocalEnvelope x ≤ (1+Real.log 4)^2*smoothedMangoldtDecayBound (x/2) := by
  have hx2 : Real.exp 1 ≤ x/2 := by linarith
  have hx2p := (Real.exp_pos 1).trans_le hx2
  have hl : 1 ≤ Real.log (x/2) := by simpa using Real.log_le_log (Real.exp_pos 1) hx2
  have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have he : Real.log (2*x) = Real.log 4+Real.log (x/2) := by
    rw [show 2*x = 4*(x/2) by ring, Real.log_mul (by norm_num) (ne_of_gt hx2p)]
  have hb : Real.log (2*x) ≤ (1+Real.log 4)*Real.log (x/2) := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hl h4]
  have hn : 0 ≤ Real.log (2*x) := by rw [he]; linarith
  have hs : (Real.log (2*x))^2 ≤ (1+Real.log 4)^2*(Real.log (x/2))^2 := by
    have hprod := mul_self_le_mul_self hn hb
    nlinarith only [hprod]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs smoothedMangoldtDecayCoefficient_pos.le)
    (Real.exp_pos (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))).le
  unfold mangoldtLocalEnvelope smoothedMangoldtDecayBound
  exact hm.trans_eq (by ring)

theorem mangoldtLocalEnvelope_tendsto_zero :
    Tendsto mangoldtLocalEnvelope atTop (𝓝 0) := by
  have hscale : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := (smoothedMangoldtDecayBound_tendsto_zero.comp hscale).const_mul ((1+Real.log 4)^2)
  apply squeeze_zero' (Eventually.of_forall mangoldtLocalEnvelope_nonneg) _ (by simpa using h)
  filter_upwards [eventually_ge_atTop (2*Real.exp 1)] with x hx
  exact mangoldtLocalEnvelope_le_scaled_decay hx

end
end JacobsthalFormal

end


section


/-! A fully specified finite-difference width and a single-variable numerical
error for the ordinary Mangoldt sum, with an explicit starting range. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

def mangoldtDifferenceRatio (x : ℝ) : ℝ :=
  Real.sqrt (mangoldtLocalEnvelope x)/(1+2*Real.sqrt (mangoldtLocalEnvelope x))

def mangoldtExplicitError (x : ℝ) : ℝ :=
  5*Real.sqrt (mangoldtLocalEnvelope x)+9*mangoldtLocalEnvelope x

theorem mangoldtDifferenceRatio_pos {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    0 < mangoldtDifferenceRatio x := by
  have := Real.sqrt_pos.mpr (mangoldtLocalEnvelope_pos hx)
  unfold mangoldtDifferenceRatio
  positivity

theorem mangoldtDifferenceRatio_lt_half (x : ℝ) : mangoldtDifferenceRatio x < 1/2 := by
  have hn := Real.sqrt_nonneg (mangoldtLocalEnvelope x)
  unfold mangoldtDifferenceRatio
  apply (div_lt_iff₀ (by positivity : 0 < 1+2*Real.sqrt (mangoldtLocalEnvelope x))).mpr
  linarith

theorem mangoldtDifferenceRatio_le_sqrt (x : ℝ) :
    mangoldtDifferenceRatio x ≤ Real.sqrt (mangoldtLocalEnvelope x) := by
  have hn := Real.sqrt_nonneg (mangoldtLocalEnvelope x)
  unfold mangoldtDifferenceRatio
  apply (div_le_iff₀ (by positivity : 0 < 1+2*Real.sqrt (mangoldtLocalEnvelope x))).mpr
  nlinarith [sq_nonneg (Real.sqrt (mangoldtLocalEnvelope x))]

theorem mangoldtLocalEnvelope_div_ratio {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtLocalEnvelope x/mangoldtDifferenceRatio x =
      Real.sqrt (mangoldtLocalEnvelope x)+2*mangoldtLocalEnvelope x := by
  have hn := Real.sqrt_pos.mpr (mangoldtLocalEnvelope_pos hx)
  have hs := Real.sq_sqrt (mangoldtLocalEnvelope_nonneg x)
  unfold mangoldtDifferenceRatio
  field_simp
  nlinarith only [hs]

/-- The same envelope bounds all three terms in every proportional window of width at most one half. -/
theorem mangoldtProportionalError_le_envelope {x θ : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hθ : 0 < θ) (hθh : θ ≤ 1/2) :
    mangoldtProportionalError θ x ≤ (9/2)*mangoldtLocalEnvelope x/θ := by
  have hx0 : 0 < x := by have := Real.exp_pos 1; linarith
  have ht := mul_le_mul_of_nonneg_right hθh hx0.le
  have htx := mul_pos hθ hx0
  have hm := smoothedMangoldtDecayBound_le_localEnvelope hx
    (show x/2 ≤ (1-θ)*x by nlinarith) (show (1-θ)*x ≤ 2*x by nlinarith)
  have hc := smoothedMangoldtDecayBound_le_localEnvelope hx
    (show x/2 ≤ x by linarith) (show x ≤ 2*x by linarith)
  have hp := smoothedMangoldtDecayBound_le_localEnvelope hx
    (show x/2 ≤ (1+θ)*x by nlinarith) (show (1+θ)*x ≤ 2*x by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left hm (sq_nonneg (1-θ))
  have h2 := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg (1+θ))
  have hsq : θ^2 ≤ 1/4 := by nlinarith
  have hcoef : (1-θ)^2+2+(1+θ)^2 ≤ 9/2 := by nlinarith only [hsq]
  have hb := mul_le_mul_of_nonneg_right hcoef (mangoldtLocalEnvelope_nonneg x)
  unfold mangoldtProportionalError
  apply div_le_div_of_nonneg_right _ hθ.le
  nlinarith only [h1, h2, h3, hb]

theorem mangoldtExplicitError_nonneg (x : ℝ) : 0 ≤ mangoldtExplicitError x := by
  have := mangoldtLocalEnvelope_nonneg x
  unfold mangoldtExplicitError
  positivity

/-- An unconditional explicit error depending only on x, valid from 2*exp(1). -/
theorem mangoldtSummatory_explicit_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    |mangoldtSummatory x/x-1| ≤ mangoldtExplicitError x := by
  have hx0 : 0 < x := by have := Real.exp_pos 1; linarith
  have hθ := mangoldtDifferenceRatio_pos hx
  have hθh := mangoldtDifferenceRatio_lt_half x
  have hstart : Real.exp 1 ≤ (1-mangoldtDifferenceRatio x)*x := by
    have := mul_le_mul_of_nonneg_right hθh.le hx0.le
    nlinarith
  have hb := mangoldtSummatory_proportional_error hθ (by linarith : mangoldtDifferenceRatio x < 1) hstart
  have he := mangoldtProportionalError_le_envelope hx hθ hθh.le
  calc
    _ ≤ mangoldtDifferenceRatio x/2+(9/2)*mangoldtLocalEnvelope x/mangoldtDifferenceRatio x :=
      hb.trans (add_le_add le_rfl he)
    _ ≤ mangoldtExplicitError x := by
      rw [mul_div_assoc, mangoldtLocalEnvelope_div_ratio hx]
      unfold mangoldtExplicitError
      linarith [mangoldtDifferenceRatio_le_sqrt x]

/-- The chosen single-variable numerical error itself tends to zero. -/
theorem mangoldtExplicitError_tendsto_zero : Tendsto mangoldtExplicitError atTop (𝓝 0) := by
  have h := (mangoldtLocalEnvelope_tendsto_zero.sqrt.const_mul 5).add
    (mangoldtLocalEnvelope_tendsto_zero.const_mul 9)
  unfold mangoldtExplicitError
  simpa using h

end
end JacobsthalFormal

end


section









set_option autoImplicit false
namespace JacobsthalFormal.PrimePowerSeparation
open scoped BigOperators
noncomputable section

/-- Standalone prime sum, connected definitionally to `primeThetaNat` by the bridge module. -/
def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)

/-- Standalone prime-power sum, with the same endpoints as `primePsiNat`. -/
def psi (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

/-- The finite set of prime bases and positive exponents below an integer endpoint. -/
def powers (n : ℕ) : Finset (Σ _p : ℕ, ℕ) :=
  ((Finset.range (n+1)).filter Nat.Prime).sigma fun p => Finset.range (Nat.log p n)

/-- Exact reindexing by the unique prime base and exponent; no prime powers are discarded. -/
theorem psi_eq_prime_logs (n : ℕ) :
    psi n = ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n : ℝ)*Real.log (p:ℝ) := by
  classical
  have he : (∑ a ∈ powers n, ArithmeticFunction.vonMangoldt (a.1^(a.2+1))) =
      ∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d := by
    apply Finset.sum_bij (fun a _ => a.1^(a.2+1))
    · intro a ha
      obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
      have hk' : a.2+1 ≤ Nat.log a.1 n := by have := Finset.mem_range.mp hk; omega
      have hle := Nat.pow_le_of_le_log (by have := Finset.mem_range.mp hpn; have := hp.two_le; omega : n≠0) hk'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.isPrimePow.pow (by omega)⟩
    · intro a ha b hb hab
      have hpa := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      obtain ⟨hp,hk⟩ := hpa.pow_inj hpb hab
      cases a
      cases b
      simp_all
    · intro d hd
      obtain ⟨hdn,hd⟩ := Finset.mem_filter.mp hd
      obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff d).mp hd
      have hdn' : d≤n := by have := Finset.mem_range.mp hdn; omega
      have hkle : k≤Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (hpow ▸ hdn')
      have hpn : p≤n := by
        calc
          p=p^1 := by simp
          _≤p^k := Nat.pow_le_pow_right hp.one_lt.le hk
          _≤n := hpow ▸ hdn'
      refine ⟨⟨p,k-1⟩,?_,?_⟩
      · apply Finset.mem_sigma.mpr
        dsimp only
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,
          Finset.mem_range.mpr (by omega)⟩
      · simpa [Nat.sub_add_cancel hk] using hpow
    · intro a ha
      rfl
  have hfilter : (∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d)=psi n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [hfilter] at he
  rw [← he]
  unfold powers
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hp']

/-- Higher powers have bases at most the integer square root. -/
theorem psi_sub_theta (n : ℕ) :
    psi n-theta n = ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
      ((Nat.log p n-1 : ℕ):ℝ)*Real.log (p:ℝ) := by
  classical
  rw [psi_eq_prime_logs,theta,← Finset.sum_sub_distrib]
  have hpoint : ∀ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n:ℝ)*Real.log (p:ℝ)-Real.log (p:ℝ)=
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
    intro p hp
    have hpn : p≤n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have hp' := (Finset.mem_filter.mp hp).2
    have hk : 1≤Nat.log p n := Nat.le_log_of_pow_le hp'.one_lt (by simpa using hpn)
    rw [Nat.cast_sub hk,Nat.cast_one]
    ring
  simp_rw [Finset.sum_congr rfl hpoint]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; have := Nat.sqrt_le_self n; omega),hprime⟩
  · intro p hp hsmall
    have hp' := (Finset.mem_filter.mp hp).2
    have hnot : ¬p≤Nat.sqrt n := by
      intro h
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩)
    have hnp : n<p^2 := by simpa only [Nat.le_sqrt',not_le] using hnot
    have hlog : Nat.log p n<2 := Nat.log_lt_of_lt_pow
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; have := hp'.two_le; omega) hnp
    have hz : Nat.log p n-1=0 := by omega
    simp [hz]

/-- Every prime base contributes at most one full logarithmic endpoint. -/
theorem prime_log_multiplicity_le {n p : ℕ} (hn : 1≤n) (hp : p.Prime) :
    (Nat.log p n:ℝ)*Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpow := Nat.pow_log_le_self p (by omega : n≠0)
  have h := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(Nat.log p n))
    (show (p:ℝ)^(Nat.log p n)≤(n:ℝ) by exact_mod_cast hpow)
  simpa only [Real.log_pow] using h

/-- The correction retains the actual count of prime bases up to sqrt(n). -/
theorem psi_sub_theta_le_prime_count {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤
      (((Finset.range (Nat.sqrt n+1)).filter Nat.Prime).card:ℝ)*Real.log (n:ℝ) := by
  rw [psi_sub_theta]
  calc
    _≤∑ _p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have h := prime_log_multiplicity_le hn hp'
      have hc : ((Nat.log p n-1:ℕ):ℝ)≤(Nat.log p n:ℝ) := by exact_mod_cast Nat.sub_le (Nat.log p n) 1
      exact (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))).trans h
    _=_ := by simp

/-- The six-wheel count is valid at every endpoint; the three small primes are retained. -/
theorem prime_count_six_wheel (m : ℕ) :
    (((Finset.range (m+1)).filter Nat.Prime).card:ℝ) ≤ (m:ℝ)/3+3 := by
  have he : ((Finset.range (m+1)).filter Nat.Prime).card=Nat.primeCounting' (m+1) := by
    rw [Nat.primeCounting',Nat.count_eq_card_filter_range]
  rw [he]
  by_cases hm : m<6
  · have h := Nat.monotone_primeCounting' (show m+1≤6 by omega)
    have h6 : Nat.primeCounting' 6=3 := by decide +kernel
    rw [h6] at h
    have hr : (Nat.primeCounting' (m+1):ℝ)≤3 := by exact_mod_cast h
    have hmR : (0:ℝ)≤m := by positivity
    linarith
  · have h := Nat.primeCounting'_add_le (a := 6) (k := 7) (by decide) (by decide) (m-6)
    have he' : 7+(m-6)=m+1 := by omega
    rw [he'] at h
    have h7 : Nat.primeCounting' 7=3 := by decide +kernel
    have h6 : Nat.totient 6=2 := by decide +kernel
    rw [h7,h6] at h
    have hd : 6*((m-6)/6)≤m-6 := Nat.mul_div_le (m-6) 6
    have hn : 3*Nat.primeCounting' (m+1)≤m+9 := by omega
    have hr : 3*(Nat.primeCounting' (m+1):ℝ)≤(m:ℝ)+9 := by exact_mod_cast hn
    linarith

/-- Explicit correction using the prime count on the six-wheel, rather than all integers. -/
theorem psi_sub_theta_le_sqrt {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤ (Real.sqrt (n:ℝ)/3+3)*Real.log (n:ℝ) := by
  have h := psi_sub_theta_le_prime_count hn
  have hc := prime_count_six_wheel (Nat.sqrt n)
  have hs : (Nat.sqrt n:ℝ)≤Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hL : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact h.trans (mul_le_mul_of_nonneg_right (hc.trans (by linarith)) hL)

end
end JacobsthalFormal.PrimePowerSeparation

end


section




/-! Connecting the new real-endpoint Mangoldt chain to the established
prime-power separation and obtaining actual prime-only bounds and asymptotics. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology BigOperators
noncomputable section

def primeThetaSummatory (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)

theorem mangoldtSummatory_eq_primePowerPsi (x : ℝ) :
    mangoldtSummatory x = PrimePowerSeparation.psi ⌊x⌋₊ := rfl

theorem primeThetaSummatory_eq_primePowerTheta (x : ℝ) :
    primeThetaSummatory x = PrimePowerSeparation.theta ⌊x⌋₊ := rfl

theorem mangoldt_primeTheta_gap_nonneg (x : ℝ) :
    0 ≤ mangoldtSummatory x-primeThetaSummatory x := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))

/-- The existing six-wheel prime-power correction, now at every real endpoint. -/
theorem mangoldt_primeTheta_gap_bound {x : ℝ} (hx : 1 ≤ x) :
    mangoldtSummatory x-primeThetaSummatory x ≤ (Real.sqrt x/3+3)*Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hnR : (1:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hn
  have hf : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le hx0
  have hl := Real.log_le_log (by linarith : (0:ℝ) < (⌊x⌋₊:ℝ)) hf
  have hs := Real.sqrt_le_sqrt hf
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta]
  exact (PrimePowerSeparation.psi_sub_theta_le_sqrt hn).trans
    (mul_le_mul (by linarith) hl (Real.log_nonneg hnR) (by positivity))

def primeThetaExplicitError (x : ℝ) : ℝ :=
  mangoldtExplicitError x+(Real.sqrt x/3+3)*Real.log x/x

/-- An explicit prime-only estimate using the proved Mangoldt error and actual prime-power correction. -/
theorem primeThetaSummatory_explicit_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    |primeThetaSummatory x/x-1| ≤ primeThetaExplicitError x := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have heq : primeThetaSummatory x/x-1 =
      (mangoldtSummatory x/x-1)-(mangoldtSummatory x-primeThetaSummatory x)/x := by ring
  rw [heq]
  calc
    _ ≤ |mangoldtSummatory x/x-1|+|(mangoldtSummatory x-primeThetaSummatory x)/x| := abs_sub _ _
    _ = |mangoldtSummatory x/x-1|+(mangoldtSummatory x-primeThetaSummatory x)/x := by
      rw [abs_of_nonneg (div_nonneg (mangoldt_primeTheta_gap_nonneg x) hx0.le)]
    _ ≤ primeThetaExplicitError x := add_le_add (mangoldtSummatory_explicit_decay hx)
      (div_le_div_of_nonneg_right (mangoldt_primeTheta_gap_bound hx1) hx0.le)

/-- The explicit normalized prime-power correction tends to zero. -/
theorem primePowerCorrection_tendsto_zero :
    Tendsto (fun x : ℝ => (Real.sqrt x/3+3)*Real.log x/x) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hone : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ => (1/3)*(Real.log x/Real.sqrt x)+3*(Real.log x/x)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hhalf.const_mul (1/3:ℝ)).add (hone.const_mul (3:ℝ))
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hs := Real.sq_sqrt hx.le
  have hr : Real.sqrt x/x = 1/Real.sqrt x := by
    apply (div_eq_div_iff (ne_of_gt hx) (ne_of_gt (Real.sqrt_pos.mpr hx))).mpr
    nlinarith only [hs]
  symm
  calc
    _ = (Real.sqrt x/x)*(Real.log x/3)+3*(Real.log x/x) := by ring
    _ = _ := by rw [hr]; ring

theorem primeThetaExplicitError_tendsto_zero : Tendsto primeThetaExplicitError atTop (𝓝 0) := by
  unfold primeThetaExplicitError
  simpa using mangoldtExplicitError_tendsto_zero.add primePowerCorrection_tendsto_zero

/-- The actual sum of log p over primes up to x has main term x. -/
theorem primeThetaSummatory_div_tendsto_one :
    Tendsto (fun x : ℝ => primeThetaSummatory x/x) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ primeThetaExplicitError_tendsto_zero
  filter_upwards [eventually_ge_atTop (2*Real.exp 1)] with x hx
  exact primeThetaSummatory_explicit_decay hx

end
end JacobsthalFormal

end


section


/-! A fixed, explicit inverse-cubic logarithmic majorant of the actual
prime-only error. Its purpose is absolute integration of the weighted tail;
its coarse coefficient does not assert the paper's sharp numerical bounds. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

def mangoldtLogDecayConstant : ℝ :=
  (1+Real.log 4)^2*smoothedMangoldtDecayCoefficient*
    (Nat.factorial 16:ℝ)*(4000*zetaContourLinearConstant)^16

def primeThetaLogDecayConstant : ℝ :=
  5*Real.sqrt mangoldtLogDecayConstant+9*mangoldtLogDecayConstant+1280

theorem mangoldtLogDecayConstant_pos : 0 < mangoldtLogDecayConstant := by
  have := smoothedMangoldtDecayCoefficient_pos
  have := zetaContourLinearConstant_ge_one
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold mangoldtLogDecayConstant
  positivity

private theorem JacobsthalFormal_PrimeThetaLogDecayV224_scaled_exp_power_bound {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k)
    (n : ℕ) : u^n*Real.exp (-u/k) ≤ (Nat.factorial n:ℝ)*k^n := by
  have hf : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (u/k) (div_nonneg hu hk.le) n
  have h1 : u^n ≤ ((Nat.factorial n:ℝ)*k^n)*Real.exp (u/k) := by
    have h2 := (div_le_iff₀ hf).mp h
    rw [div_pow] at h2
    have h3 := (div_le_iff₀ (pow_pos hk n)).mp h2
    nlinarith only [h3]
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u/k)).le
  have he : Real.exp (u/k)*Real.exp (-u/k) = 1 := by
    rw [← Real.exp_add]
    rw [show u/k + -u/k = 0 by ring, Real.exp_zero]
  calc
    _ ≤ ((Nat.factorial n:ℝ)*k^n)*Real.exp (u/k)*Real.exp (-u/k) := h4
    _ = _ := by rw [mul_assoc, he, mul_one]

/-- The local envelope is integrably small after taking its square root. -/
theorem mangoldtLocalEnvelope_log_six_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtLocalEnvelope x*(Real.log (x/2))^6 ≤ mangoldtLogDecayConstant := by
  have hl : 1 ≤ Real.log (x/2) := by
    have h : Real.exp 1 ≤ x/2 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hk : 0 < 4000*zetaContourLinearConstant := by
    have := zetaContourLinearConstant_ge_one
    positivity
  have hpow := JacobsthalFormal_PrimeThetaLogDecayV224_scaled_exp_power_bound (Real.sqrt_nonneg (Real.log (x/2))) hk 16
  have hs : (Real.sqrt (Real.log (x/2)))^16 = (Real.log (x/2))^8 := by
    rw [show 16 = 2*8 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  rw [hs] at hpow
  have henv := mul_le_mul_of_nonneg_right (mangoldtLocalEnvelope_le_scaled_decay hx)
    (pow_nonneg (by linarith : 0 ≤ Real.log (x/2)) 6)
  have hc : 0 ≤ (1+Real.log 4)^2*smoothedMangoldtDecayCoefficient :=
    mul_nonneg (sq_nonneg _) smoothedMangoldtDecayCoefficient_pos.le
  have hb := mul_le_mul_of_nonneg_left hpow hc
  calc
    _ ≤ (1+Real.log 4)^2*smoothedMangoldtDecayBound (x/2)*(Real.log (x/2))^6 := henv
    _ = ((1+Real.log 4)^2*smoothedMangoldtDecayCoefficient)*
        ((Real.log (x/2))^8*Real.exp (-Real.sqrt (Real.log (x/2))/(4000*zetaContourLinearConstant))) := by
      unfold smoothedMangoldtDecayBound
      ring
    _ ≤ mangoldtLogDecayConstant := by simpa only [mangoldtLogDecayConstant, mul_assoc] using hb

theorem mangoldtExplicitError_log_cube_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    mangoldtExplicitError x ≤
      (5*Real.sqrt mangoldtLogDecayConstant+9*mangoldtLogDecayConstant)/(Real.log (x/2))^3 := by
  have hl : 1 ≤ Real.log (x/2) := by
    have h : Real.exp 1 ≤ x/2 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hl0 : 0 < Real.log (x/2) := by linarith
  have hL : 1 ≤ (Real.log (x/2))^3 := one_le_pow₀ hl
  have hu := mangoldtLocalEnvelope_nonneg x
  have hb := mangoldtLocalEnvelope_log_six_bound hx
  have hs : Real.sqrt (mangoldtLocalEnvelope x)*(Real.log (x/2))^3 ≤
      Real.sqrt mangoldtLogDecayConstant := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = mangoldtLocalEnvelope x*(Real.log (x/2))^6 := by
        rw [mul_pow, Real.sq_sqrt hu]
        ring
      _ ≤ _ := hb
  have hh : (Real.log (x/2))^3 ≤ (Real.log (x/2))^6 := by
    nlinarith only [hL, sq_nonneg ((Real.log (x/2))^3-1)]
  have hu3 := (mul_le_mul_of_nonneg_left hh hu).trans hb
  apply (le_div_iff₀ (pow_pos hl0 3)).mpr
  unfold mangoldtExplicitError
  nlinarith only [hs, hu3]

/-- A concrete logarithmic majorant for the higher-prime-power correction. -/
theorem primePowerCorrection_log_cube_bound {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    (Real.sqrt x/3+3)*Real.log x/x ≤ 1280/(Real.log (x/2))^3 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1.le
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hl2 : 0 < Real.log (x/2) := Real.log_pos (by
    have he' : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith)
  have hll : Real.log (x/2) ≤ Real.log x :=
    Real.log_le_log (by linarith) (by linarith)
  have hp := Real.pow_div_factorial_le_exp (Real.log x/2) (show 0 ≤ Real.log x/2 by positivity) 4
  rw [Real.exp_half, Real.exp_log hx0] at hp
  norm_num [Nat.factorial] at hp
  have hp' : (Real.log x)^4 ≤ 384*Real.sqrt x := by nlinarith only [hp]
  have hdiv : Real.log x/Real.sqrt x ≤ 384/(Real.log x)^3 := by
    apply (div_le_div_iff₀ hs (pow_pos hl 3)).mpr
    nlinarith only [hp']
  have hsmall : (Real.sqrt x/3+3)/Real.sqrt x ≤ 10/3 := by
    apply (div_le_iff₀ hs).mpr
    linarith
  have hlog : 0 ≤ Real.log x/Real.sqrt x := by positivity
  calc
    _ = ((Real.sqrt x/3+3)/Real.sqrt x)*(Real.log x/Real.sqrt x) := by
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hx0.le]
    _ ≤ (10/3)*(Real.log x/Real.sqrt x) := mul_le_mul_of_nonneg_right hsmall hlog
    _ ≤ (10/3)*(384/(Real.log x)^3) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 1280/(Real.log x)^3 := by ring
    _ ≤ 1280/(Real.log (x/2))^3 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hl2 3)
        (pow_le_pow_left₀ hl2.le hll 3)

theorem primeThetaLogDecayConstant_pos : 0 < primeThetaLogDecayConstant := by
  have := mangoldtLogDecayConstant_pos
  unfold primeThetaLogDecayConstant
  positivity

/-- An unconditional integrable-strength bound for the actual prime sum. -/
theorem primeThetaSummatory_log_cube_decay {x : ℝ} (hx : 2*Real.exp 1 ≤ x) :
    |primeThetaSummatory x/x-1| ≤ primeThetaLogDecayConstant/(Real.log (x/2))^3 := by
  have h := add_le_add (mangoldtExplicitError_log_cube_bound hx)
    (primePowerCorrection_log_cube_bound hx)
  exact (primeThetaSummatory_explicit_decay hx).trans (h.trans_eq (by
    unfold primeThetaLogDecayConstant
    ring))

end
end JacobsthalFormal

end

namespace SharpBounds.TrudgianEstimate
open JacobsthalFormal

/-- A sufficient starting point for the Euler-cell estimate at coefficient 1000. -/
noncomputable def tailStart : ℝ :=
  max (2 * Real.exp 1) (Real.exp (max 4 (32000 * primeThetaLogDecayConstant)))

private theorem thetaError {x : ℝ} (hx : tailStart ≤ x) :
    |primeThetaSummatory x - x| ≤ x / (4000 * (Real.log x)^2) := by
  have hs := (le_max_left _ _).trans hx
  have hb := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hb
  have hl := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hl
  have h4 : 4 ≤ Real.log x := (le_max_left _ _).trans hl
  have hD : 32000 * primeThetaLogDecayConstant ≤ Real.log x := (le_max_right _ _).trans hl
  have hh : Real.log x/2 ≤ Real.log (x/2) := by
    rw [Real.log_div hx0.ne' (by norm_num : (2:ℝ) ≠ 0)]
    linarith only [Real.log_two_lt_d9,h4]
  have h1 : 0 < Real.log x := by linarith
  have h2 : 0 < Real.log (x/2) := by linarith
  have hrate : primeThetaLogDecayConstant / (Real.log (x/2))^3 ≤ 1/(4000*(Real.log x)^2) := by
    apply (div_le_div_iff₀ (pow_pos h2 _) (by positivity)).mpr
    calc
      _ ≤ (Real.log x/32000) * (4000*(Real.log x)^2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hD]) (by positivity)
      _ = (Real.log x/2)^3 := by ring
      _ ≤ 1*(Real.log (x/2))^3 := by
        rw [one_mul]; exact pow_le_pow_left₀ (by positivity) hh _
  have he := (primeThetaSummatory_log_cube_decay hs).trans hrate
  calc
    _ = |(primeThetaSummatory x/x-1)*x| := by congr 1; field_simp
    _ = |primeThetaSummatory x/x-1| * x := by rw [abs_mul,abs_of_pos hx0]
    _ ≤ _ := (mul_le_mul_of_nonneg_right he hx0.le).trans_eq (by ring)

/-- At every real point past the displayed cutoff the required interval contains a prime. -/
theorem prime_in_tail {x : ℝ} (hx : tailStart ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x + x/(1000*(Real.log x)^2) := by
  have hb := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hb
  have hl := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hl
  have hl4 : 4 ≤ Real.log x := (le_max_left _ _).trans hl
  let h := x/(1000*(Real.log x)^2)
  let y := x+h
  have hlogpos : 0 < Real.log x := by linarith
  have hd : 0 < 1000*(Real.log x)^2 := by positivity
  have hpos : 0 < h := div_pos hx0 hd
  have hle : x ≤ y := by dsimp [y]; linarith
  have hyr : y ≤ 2*x := by
    have hlge : 1 ≤ 1000*(Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x-4)]
    have hh : h ≤ x := (div_le_iff₀ hd).mpr (by simpa using mul_le_mul_of_nonneg_left hlge hx0.le)
    dsimp [y]; linarith
  have hxerr := (abs_le.mp (thetaError hx)).2
  have hyerr := (abs_le.mp (thetaError (hx.trans hle))).1
  have ly := Real.log_le_log hx0 hle
  have herr : y / (4000*(Real.log y)^2) ≤ 2*x / (4000*(Real.log x)^2) := by
    apply div_le_div₀ (by positivity) hyr (by nlinarith [sq_nonneg (Real.log x-4)])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ly _) (by norm_num)
  have eh : x/(4000*(Real.log x)^2) = h/4 := by dsimp [h]; ring
  have ey : 2*x/(4000*(Real.log x)^2) = h/2 := by dsimp [h]; ring
  have increase : primeThetaSummatory x < primeThetaSummatory y := by
    rw [eh] at hxerr
    rw [ey] at herr
    dsimp [y] at hyerr ⊢
    linarith only [hxerr,hyerr,herr,hpos,show y = x+h from rfl]
  by_contra! hn
  have eq : (Finset.range (⌊y⌋₊+1)).filter Nat.Prime =
      (Finset.range (⌊x⌋₊+1)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hq,hp⟩
      have hqy : (q:ℝ) ≤ y := (Nat.le_floor_iff (hx0.le.trans hle)).mp hq
      have hqx : (q:ℝ) ≤ x := le_of_not_gt fun hh => (not_lt_of_ge hqy) (hn q hp hh)
      exact ⟨Nat.le_floor hqx,hp⟩
    · exact fun ⟨hq,hp⟩ => ⟨hq.trans (Nat.floor_mono hle),hp⟩
  unfold primeThetaSummatory at increase
  rw [eq] at increase
  exact (lt_irrefl _) increase

end SharpBounds.TrudgianEstimate

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21TrudgianShortLog2GapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21TrudgianShortLog2GapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tr/b21-trudgian-short-log2-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Trudgian's explicit short-interval prime theorem.
    There exists `x₀ ≥ 2` such that for all `x ≥ x₀`, there is at least one prime in
    `(x, x + x / (C * (log x)²)]` (higher `C` is sharper; Trudgian 2016 proved `C = 111` for `x ≥ 2,898,242`). -/
def B21TrudgianShortLog2GapBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
    1 ≤ Nat.primeCounting (Nat.floor (x + x / (C * (Real.log x) ^ 2))) - Nat.primeCounting (Nat.floor x)

theorem target_bound : B21TrudgianShortLog2GapBound (1000) := by
  let start : ℝ := max 2 TrudgianEstimate.tailStart
  refine ⟨by norm_num, start, le_max_left _ _, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by have := (le_max_left (2 : ℝ) TrudgianEstimate.tailStart).trans hx; linarith
  let y := x + x / (1000 * (Real.log x) ^ 2)
  obtain ⟨q, hq, hxq, hqy⟩ := TrudgianEstimate.prime_in_tail ((le_max_right _ _).trans hx)
  have hxy : x ≤ y := hxq.le.trans hqy
  have hsmall : Nat.primesLE (Nat.floor x) ⊆ Nat.primesLE (Nat.floor y) :=
    Nat.primesLE_mono (Nat.floor_mono hxy)
  have hqmem : q ∈ Nat.primesLE (Nat.floor y) := Nat.mem_primesLE.mpr ⟨Nat.le_floor hqy, hq⟩
  have hqout : q ∉ Nat.primesLE (Nat.floor x) := by
    intro h
    exact (not_le_of_gt hxq) ((Nat.le_floor_iff hx0).mp (Nat.mem_primesLE.mp h).1)
  have hs : Nat.primesLE (Nat.floor x) ⊂ Nat.primesLE (Nat.floor y) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsmall, fun h => hqout (h ▸ hqmem)⟩
  have hcard := Finset.card_lt_card hs
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  change 1 ≤ Nat.primeCounting (Nat.floor y) - Nat.primeCounting (Nat.floor x)
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
