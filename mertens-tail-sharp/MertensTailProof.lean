import V6AdaptivePerron
import JacobsthalFormal.PrimeChebyshevV28
import JacobsthalFormal.PrimeCountingExplicitV227

/-! The cubic Mertens tail argument from EulerCellRH V8ChebyshevSqrtPerron. -/
namespace JacobsthalFormal.V8Transfer
open JacobsthalLean MeasureTheory intervalIntegral Filter Set Metric
open V6Transfer
open scoped Topology Interval BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

def CSharp : ℝ := 14*Real.sqrt aAdaptive+1280

theorem sqrt_aAdaptive_decimal_square :
    (71/10:ℝ)*(10:ℝ)^107<((842615/10^5:ℝ)*(10:ℝ)^53)^2 := by norm_num

theorem sqrt_aAdaptive_upper : Real.sqrt aAdaptive≤(842615/10^5:ℝ)*(10:ℝ)^53 := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num,?_⟩
  exact aAdaptive_upper_precise.trans sqrt_aAdaptive_decimal_square.le

theorem CSharp_upper_precise : CSharp≤(1179662/10^6:ℝ)*(10:ℝ)^55 := by
  unfold CSharp
  have h := sqrt_aAdaptive_upper
  linarith only [h]

theorem CSharp_upper : CSharp≤(118/100:ℝ)*(10:ℝ)^55 := by
  apply CSharp_upper_precise.trans
  norm_num

theorem CSharp_ge_1280 : (1280:ℝ)≤CSharp := by
  unfold CSharp
  linarith [Real.sqrt_nonneg aAdaptive]

theorem CSharp_pos : 0<CSharp := lt_of_lt_of_le (by norm_num) CSharp_ge_1280

private theorem theta_linear_native {t : ℝ} (ht : 2 ≤ t) :
    |primeThetaSummatory t - t| ≤ t := by
  have hu : primeThetaSummatory t ≤ t * Real.log 4 :=
    (primeThetaNat_le ⌊t⌋₊).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
        (Real.log_nonneg (by norm_num)))
  have hn := (primeThetaSummatory_nonneg_and_le (by linarith : (1 : ℝ) ≤ t)).1
  have hl : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hh := Real.log_two_lt_d9
    norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ t by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem theta_relative_linear {x : ℝ} (hx : 2≤x) : |primeThetaSummatory x/x-1|≤1 := by
  have hx0 : 0<x := by linarith
  have h := theta_linear_native hx
  rw [show primeThetaSummatory x/x-1=(primeThetaSummatory x-x)/x by field_simp,
    abs_div,abs_of_pos hx0]
  exact (div_le_iff₀ hx0).mpr (by simpa using h)

theorem envelope_log_bounds {x : ℝ} (hx : 2*Real.exp 1≤x) :
    V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x*(Real.log (x/2))^6≤aAdaptive ∧
    Real.sqrt (V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x)*(Real.log (x/2))^3≤Real.sqrt aAdaptive := by
  have hx2 : Real.exp 1 ≤ x/2 := by linarith
  have hx2p := (Real.exp_pos 1).trans_le hx2
  have hl : 1 ≤ Real.log (x/2) := by simpa using Real.log_le_log (Real.exp_pos 1) hx2
  have hl0 : 0 < Real.log (x/2) := by linarith
  let k : ℝ := 4000 * V6Transfer.EnvelopeTransfer.zetaContourLinearConstantSharp
  have hk : 0 < k := by dsimp [k]; have := V6Transfer.EnvelopeTransfer.zetaContourLinearConstantSharp_ge_one; positivity
  have hpow : (Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k) ≤
      (Nat.factorial 16 : ℝ) * k^16 := by
    let u := Real.sqrt (Real.log (x/2))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hf : (0:ℝ) < Nat.factorial 16 := by exact_mod_cast Nat.factorial_pos 16
    have hp := Real.pow_div_factorial_le_exp (u / k) (div_nonneg hu hk.le) 16
    have h1 : u^16 ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) := by
      have h2 := (div_le_iff₀ hf).mp hp
      rw [div_pow] at h2
      have h3 := (div_le_iff₀ (pow_pos hk 16)).mp h2
      nlinarith only [h3]
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u / k)).le
    have hexp1 : Real.exp (u / k) * Real.exp (-u / k) = 1 := by
      rw [← Real.exp_add, show u/k + -u/k = 0 by ring, Real.exp_zero]
    have hu16 : u^16 = (Real.log (x/2))^8 := by
      dsimp [u]; rw [show 16 = 2 * 8 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    calc
      (Real.log (x/2))^8 * Real.exp (-u / k) = u^16 * Real.exp (-u / k) := by rw [hu16]
      _ ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) * Real.exp (-u / k) := h4
      _ = (Nat.factorial 16 : ℝ) * k^16 := by rw [mul_assoc, hexp1, mul_one]
  have hlog2x : (Real.log (2*x))^2 ≤ (1 + Real.log 4)^2 * (Real.log (x/2))^2 := by
    have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
    have he : Real.log (2*x) = Real.log 4 + Real.log (x/2) := by
      rw [show 2*x = 4*(x/2) by ring, Real.log_mul (by norm_num) hx2p.ne']
    have hb : Real.log (2*x) ≤ (1 + Real.log 4) * Real.log (x/2) := by
      rw [he]; nlinarith [mul_le_mul_of_nonneg_left hl h4]
    have hn : 0 ≤ Real.log (2*x) := by rw [he]; linarith
    nlinarith [mul_self_le_mul_self hn hb]
  have henv6 : V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤ V6Transfer.EnvelopeTransfer.mangoldtLogDecayConstantSharp := by
    calc
      V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤
          V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp * ((1 + Real.log 4)^2 * (Real.log (x/2))^2) *
            Real.exp (-Real.sqrt (Real.log (x/2)) / k) * (Real.log (x/2))^6 := by
        unfold V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog2x V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp_pos.le)
            (Real.exp_pos _).le) (pow_nonneg hl0.le 6)
      _ = ((1 + Real.log 4)^2 * V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp) *
          ((Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k)) := by ring
      _ ≤ V6Transfer.EnvelopeTransfer.mangoldtLogDecayConstantSharp := by
        have hm := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (sq_nonneg (1 + Real.log 4)) V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp_pos.le)
        simpa only [V6Transfer.EnvelopeTransfer.mangoldtLogDecayConstantSharp, k, mul_assoc] using hm
  have hu_nonneg : 0 ≤ V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x := by
    unfold V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp
    have := V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp_pos
    positivity
  have hsqrt_b : Real.sqrt (V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x) * (Real.log (x/2))^3 ≤
      Real.sqrt V6Transfer.EnvelopeTransfer.mangoldtLogDecayConstantSharp := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 := by
        rw [mul_pow, Real.sq_sqrt hu_nonneg]<;> ring
      _ ≤ _ := henv6
  exact ⟨henv6,hsqrt_b⟩

theorem primeTheta_log_cube_CSharp_large {x : ℝ} (hx4 : 2*Real.exp 4≤x) :
    |primeThetaSummatory x/x-1|≤CSharp/(Real.log (x/2))^3 := by
  have hx : 2*Real.exp 1≤x := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤4)) (by norm_num : (0:ℝ)≤2)).trans hx4
  have hx2 : 2≤x := by linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  have hx0 : 0<x := by linarith
  have hl : 1≤Real.log (x/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤x/2 by linarith)
  have hl0 : 0<Real.log (x/2) := by linarith
  obtain ⟨henv6,hsqrt_b⟩ := envelope_log_bounds hx
  have hu_nonneg : 0≤V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x := by
    unfold V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp
    have := V6Transfer.EnvelopeTransfer.smoothedMangoldtDecayCoefficientSharp_pos
    positivity
  by_cases hU : V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x≤1
  · have husqrt : V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x≤
        Real.sqrt (V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hu_nonneg,hU]
    have hpsi_cube : V6Transfer.EnvelopeTransfer.mangoldtExplicitErrorSharp x≤
        14*Real.sqrt aAdaptive/(Real.log (x/2))^3 := by
      apply (le_div_iff₀ (pow_pos hl0 3)).mpr
      unfold V6Transfer.EnvelopeTransfer.mangoldtExplicitErrorSharp
      have hm := mul_le_mul_of_nonneg_right husqrt (pow_nonneg hl0.le 3)
      nlinarith only [hsqrt_b,hm]
    have hx1 : 1 ≤ x := by have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1); linarith
    have hgap : |primeThetaSummatory x / x - 1| ≤
        |mangoldtSummatory x / x - 1| + (Real.sqrt x / 3 + 3) * Real.log x / x := by
      rw [show primeThetaSummatory x / x - 1 =
        (mangoldtSummatory x / x - 1) - (mangoldtSummatory x - primeThetaSummatory x) / x by ring]
      calc
        _ ≤ |mangoldtSummatory x / x - 1| + |(mangoldtSummatory x - primeThetaSummatory x) / x| :=
          abs_sub _ _
        _ = |mangoldtSummatory x / x - 1| + (mangoldtSummatory x - primeThetaSummatory x) / x := by
          rw [abs_of_nonneg (div_nonneg (mangoldt_primeTheta_gap_nonneg x) hx0.le)]
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (mangoldt_primeTheta_gap_bound hx1) hx0.le)
    refine hgap.trans ((add_le_add ((V6Transfer.EnvelopeTransfer.mangoldtSummatory_explicit_decay_sharp hx4).trans hpsi_cube)
      (primePowerCorrection_log_cube_bound hx)).trans_eq ?_)
    unfold CSharp
    ring
  · have h1 : 1≤V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x := (lt_of_not_ge hU).le
    have hl6 : (Real.log (x/2))^6≤aAdaptive := by
      exact (show (Real.log (x/2))^6≤V6Transfer.EnvelopeTransfer.mangoldtLocalEnvelopeSharp x*(Real.log (x/2))^6 by
        nlinarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg hl0.le 6)]).trans henv6
    have hl3 : (Real.log (x/2))^3≤Real.sqrt aAdaptive := by
      apply Real.le_sqrt_of_sq_le
      convert hl6 using 1 <;> ring
    apply (theta_relative_linear hx2).trans
    apply (le_div_iff₀ (pow_pos hl0 3)).mpr
    unfold CSharp
    nlinarith only [hl3,Real.sqrt_nonneg aAdaptive]

theorem primeTheta_log_cube_CSharp_small5 {x : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hx4 : x ≤ Real.exp 5) :
    |primeThetaSummatory x/x-1| ≤ CSharp/(Real.log (x/2))^3 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : Real.log x ≤ 5 := by simpa using Real.log_le_log hx0 hx4
  have hL : 1 ≤ Real.log (x/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x/2 by linarith)
  have hL4 : Real.log (x/2) ≤ 5 := (Real.log_le_log (by positivity) (by linarith : x/2≤x)).trans hlx
  obtain ⟨hn,hu⟩ := primeThetaSummatory_nonneg_and_le hx1
  have hnorm0 : 0 ≤ primeThetaSummatory x/x := div_nonneg hn hx0.le
  have hnorm4 : primeThetaSummatory x/x ≤ 5 := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlx hx0.le]
  have hb : |primeThetaSummatory x/x-1| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := pow_le_pow_left₀ (show 0≤Real.log (x/2) by linarith) hL4 3
  have hC := CSharp_ge_1280
  apply hb.trans
  apply (le_div_iff₀ (by positivity : 0 < (Real.log (x/2))^3)).mpr
  norm_num at hp
  linarith

theorem primeTheta_log_cube_CSharp {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |primeThetaSummatory x/x-1| ≤ CSharp/(Real.log (x/2))^3 := by
  by_cases hbig : 2*Real.exp 4 ≤ x
  · exact primeTheta_log_cube_CSharp_large hbig
  · have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hb : 2*Real.exp 4 ≤ Real.exp 5 := by
      calc
        _ ≤ Real.exp 1*Real.exp 4 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 4).le
        _ = _ := by rw [←Real.exp_add];norm_num
    exact primeTheta_log_cube_CSharp_small5 hx ((le_of_not_ge hbig).trans hb)

theorem weighted_CSharp_of_large_theta (hBig : ∀ x : ℝ, Real.exp 4 ≤ x →
      |primeThetaSummatory x/x-1| ≤ CSharp/(Real.log (x/2))^3)
    {a : ℝ} (ha : 2 * Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a - mertensWeightedConstant| ≤
      6 * CSharp / (Real.log a)^2 := by
  have hTheta {x : ℝ} (hx : 2*Real.exp 1≤x) :
      |primeThetaSummatory x/x-1| ≤ CSharp/(Real.log (x/2))^3 := by
    by_cases hh : x≤Real.exp 4
    · exact primeTheta_log_cube_CSharp_small5 hx (hh.trans (Real.exp_le_exp.mpr (by norm_num)))
    · exact hBig x (le_of_not_ge hh)
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have ha2 : 2 < a := by linarith
  have htail_abs : |∫ t in Ioi a, primeThetaWeightedError t| ≤
      CSharp / (2 * (Real.log (a/2))^2) := by
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (f := primeThetaWeightedError) (μ := volume.restrict (Ioi a))
    simp only [Real.norm_eq_abs] at hnorm
    have hmono := integral_mono_ae (primeThetaWeightedError_integrable ha).abs
      ((primeThetaLogCubicKernel_integrable ha2).const_mul CSharp)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_ge : 2 * Real.exp 1 ≤ t := ha.trans ht.le
        have ht0 : 0 < t := by linarith
        rw [show primeThetaWeightedError t = (primeThetaSummatory t / t - 1) / t by
          unfold primeThetaWeightedError; field_simp [ht0.ne', pow_two],
          abs_div, abs_of_pos ht0]
        exact (div_le_div_of_nonneg_right (hTheta ht_ge) ht0.le).trans_eq
          (by unfold primeThetaLogCubicKernel<;> ring))
    rw [MeasureTheory.integral_const_mul, primeThetaLogCubicKernel_integral ha2] at hmono
    exact hnorm.trans (by simpa only [mul_one_div] using hmono)
  have hsum_err : |mertensWeightedRemainder a - mertensWeightedConstant| ≤
      CSharp / (Real.log (a/2))^3 +
        CSharp / (2 * (Real.log (a/2))^2) := by
    rw [mertensWeightedRemainder_series_tail_identity ha]
    exact (abs_sub _ _).trans (add_le_add (hTheta ha) htail_abs)
  have hL : 1 ≤ Real.log (a/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ a/2 by linarith)
  have hLp : 0 < Real.log (a/2) := by linarith
  have hlp : 0 < Real.log a := Real.log_pos ha1
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : Real.log a ≤ 2 * Real.log (a/2) := by
    rw [show Real.log a = Real.log (a/2) + Real.log 2 by rw [Real.log_div ha0.ne' (by norm_num)]<;> ring]
    linarith
  have hs : (Real.log a)^2 ≤ 4 * (Real.log (a/2))^2 := by
    nlinarith [mul_self_le_mul_self hlp.le hl]
  have hpow : (Real.log (a/2))^2 ≤ (Real.log (a/2))^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log (a/2)))]
  have hb := div_le_div_of_nonneg_left CSharp_pos.le (pow_pos hLp 2) hpow
  calc
    _ ≤ CSharp / (Real.log (a/2))^3 +
        CSharp / (2 * (Real.log (a/2))^2) := hsum_err
    _ ≤ 3 * CSharp / (2 * (Real.log (a/2))^2) :=
      (add_le_add hb le_rfl).trans_eq (by ring)
    _ ≤ 6 * CSharp / (Real.log a)^2 := by
      apply (div_le_div_iff₀ (by positivity) (pow_pos hlp 2)).mpr
      have hm := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 3 * CSharp from
          mul_nonneg (by norm_num) CSharp_pos.le)
      nlinarith only [hm]

theorem weighted_CSharp_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |mertensWeightedRemainder a-mertensWeightedConstant| ≤ 6*CSharp/(Real.log a)^2 := by
  apply weighted_CSharp_of_large_theta _ ha
  intro x hx
  have hb : 2*Real.exp 1≤Real.exp 4 := by
    have htwo : (2:ℝ)≤Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
    calc
      _ ≤ Real.exp 3*Real.exp 1 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 1).le
      _ = _ := by rw [←Real.exp_add];norm_num
  exact primeTheta_log_cube_CSharp (hb.trans hx)

theorem harmonic_CSharp_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*CSharp/(Real.log a)^3 := by
  apply V5Transfer.harmonic_cube_of_weighted_square ha CSharp_pos.le
  intro t ht
  exact weighted_CSharp_unconditional (ha.trans ht)

end
end JacobsthalFormal.V8Transfer
