import Subcubic.RankinQuadrature
import Subcubic.RankinPrefixBound

/-! A certificate interface for numerical Rankin exponents, with outward
endpoint rounding and no unproved numerical integration premise. -/
namespace Subcubic
open Set MeasureTheory

theorem rankin_integral_enlargement {a δ : ℚ} {n : ℕ} {u : ℝ}
    (ha : (5 : ℝ) < a) (hδ : (0 : ℝ) < δ) (hn : 0 < n)
    (hend : gridPoint a δ n ≤ 20) (hstart : (a : ℝ) ≤ Real.log 100000)
    (hu0 : Real.log 100000 ≤ u) (hu : u ≤ gridPoint a δ n) :
    (∫ v in (Real.log 100000)..u, Real.exp (v/5)/v) < rankinCellSum a δ n := by
  have hab : (a : ℝ) ≤ gridPoint a δ n := hstart.trans (hu0.trans hu)
  have hc := rankinKernel_continuousOn (b := gridPoint a δ n) (by linarith : (0 : ℝ) < a)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (a : ℝ) (gridPoint a δ n))] rankinKernel := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact div_nonneg (Real.exp_pos _).le (by linarith [hv.1])
  exact (intervalIntegral.integral_mono_interval hstart hu0 hu hnonneg
    (hc.intervalIntegrable_of_Icc hab)).trans_lt (rankin_integral_grid_upper ha hδ hn hend)

theorem rankinLogBound_le_certificate {a δ : ℚ} {n : ℕ} {u l s C I E G : ℝ}
    (ha : (5 : ℝ) < a) (hδ : (0 : ℝ) < δ) (hn : 0 < n)
    (hend : gridPoint a δ n ≤ 20) (hstart : (a : ℝ) ≤ Real.log 100000)
    (hu0 : Real.log 100000 ≤ u) (hlo : l ≤ u) (hhi : u ≤ gridPoint a δ n)
    (hs : 0 ≤ s) (hI : rankinCellSum a δ n ≤ I)
    (hE : rankinExpUpper (gridPoint a δ n/5) ≤ E)
    (hcert : -s/5*l+C+I+5*E/(a : ℝ)^3 ≤ G) :
    rankinExplicitLogBound C s u ≤ G := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hg0 : 0 < gridPoint (a : ℝ) δ n := ha0.trans_le (hstart.trans (hu0.trans hhi))
  have hi := (rankin_integral_enlargement ha hδ hn hend hstart hu0 hhi).le.trans hI
  have he : Real.exp (u/5) ≤ E :=
    (Real.exp_le_exp.mpr (by linarith : u/5 ≤ gridPoint a δ n/5)).trans
      ((rankinExpUpper_bound (by positivity) (by linarith)).trans hE)
  have hd : (a : ℝ)^3 ≤ (Real.log 100000)^3 := pow_le_pow_left₀ ha0.le hstart 3
  have ht : 5*Real.exp (u/5)/(Real.log 100000)^3 ≤ 5*E/(a : ℝ)^3 :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos ha0 3) hd).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (pow_pos ha0 3).le)
  have hl : -s/5*u ≤ -s/5*l := mul_le_mul_of_nonpos_left hlo (by linarith)
  unfold rankinExplicitLogBound
  linarith only [hi, ht, hl, hcert]

end Subcubic
