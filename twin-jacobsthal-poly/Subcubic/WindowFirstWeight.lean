import Subcubic.ExponentPrimeTransfer
import Subcubic.WindowIntegralCertificates
import Subcubic.WindowPrimeBounds

/-! The C1 exponent weight underlying the nonlinear first-regime prime sum. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

noncomputable def windowFirstWeight (w : SieveWindow) (b : ℝ) : ℝ :=
  sieveNumerator (windowFirstArgument w b)*betaWeight w.τ w.k₂ 1 b

noncomputable def windowFirstWeightDeriv (w : SieveWindow) (b : ℝ) : ℝ :=
  (sieveIntegrand (windowFirstArgument w b-1)*(-w.k₁))*betaWeight w.τ w.k₂ 1 b+
    sieveNumerator (windowFirstArgument w b)*((1-w.k₂*w.τ)/((w.τ-b)^2*1))

theorem window_first_argument_hasDerivAt (w : SieveWindow) (b : ℝ) :
    HasDerivAt (windowFirstArgument w) (-w.k₁) b := by
  simpa only [zero_sub,neg_mul,one_mul] using
    (((hasDerivAt_const b w.τ).sub (hasDerivAt_id b)).mul_const w.k₁)

theorem window_first_numerator_continuous {w : SieveWindow} (hw : WindowAdmissible w) :
    ContinuousOn (fun b => sieveNumerator (windowFirstArgument w b)) (Icc w.b₀ w.b₃) := by
  intro b hb
  exact ((sieveNumerator_hasDerivAt (window_first_argument_bounds hw hb).1).comp b
    (window_first_argument_hasDerivAt w b)).continuousAt.continuousWithinAt

theorem window_first_weight_nonneg {w : SieveWindow} (hw : WindowAdmissible w)
    {b : ℝ} (hb : b ∈ Icc w.b₀ w.b₃) : 0 ≤ windowFirstWeight w b := by
  exact mul_nonneg (le_trans (by norm_num) (sieveNumerator_one_le (window_first_argument_bounds hw hb).1))
    (betaWeight_nonneg hw.k₂_pos (by norm_num) hw.end_lt_tau
      (hb.2.trans (hw.three_lt_split.trans hw.split_lt_end).le))

theorem window_first_weight_antitone {w : SieveWindow} (hw : WindowAdmissible w) :
    AntitoneOn (windowFirstWeight w) (Icc w.b₀ w.b₃) := by
  intro a ha b hb hab
  have hua := window_first_argument_bounds hw ha
  have hub := window_first_argument_bounds hw hb
  have hu : windowFirstArgument w b ≤ windowFirstArgument w a :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hab w.τ) hw.k₁_pos.le
  have hn := sieveNumerator_strictMono.monotoneOn
    ⟨hub.1,by linarith [hub.2]⟩ ⟨hua.1,by linarith [hua.2]⟩ hu
  have hkA : 1 < w.k₂*w.τ := by
    have h := (div_lt_iff₀ hw.k₂_pos).mp hw.end_lt_tau
    nlinarith only [h]
  have ht : w.b₃ < w.τ := hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau)
  have hbeta := (strictAntiOn_betaWeight hkA (by norm_num : (0:ℝ)<1)).antitoneOn
    (ha.2.trans_lt ht) (hb.2.trans_lt ht) hab
  have hnb : 0 ≤ sieveNumerator (windowFirstArgument w b) :=
    le_trans (by norm_num) (sieveNumerator_one_le hub.1)
  have hba := betaWeight_nonneg hw.k₂_pos (by norm_num : (0:ℝ)<1) hw.end_lt_tau
    (ha.2.trans (hw.three_lt_split.trans hw.split_lt_end).le)
  exact (mul_le_mul_of_nonneg_left hbeta hnb).trans (mul_le_mul_of_nonneg_right hn hba)

theorem window_first_weight_hasDerivAt {w : SieveWindow} (hw : WindowAdmissible w)
    {b : ℝ} (hb : b ∈ Icc w.b₀ w.b₃) :
    HasDerivAt (windowFirstWeight w) (windowFirstWeightDeriv w b) b := by
  exact ((sieveNumerator_hasDerivAt (window_first_argument_bounds hw hb).1).comp b
    (window_first_argument_hasDerivAt w b)).mul
    (hasDerivAt_betaWeight
      (hb.2.trans_lt (hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau))) (by norm_num))

theorem window_first_weight_derivative_continuous {w : SieveWindow} (hw : WindowAdmissible w) :
    ContinuousOn (windowFirstWeightDeriv w) (Icc w.b₀ w.b₃) := by
  have hc : ContinuousOn (windowFirstArgument w) (Icc w.b₀ w.b₃) :=
    fun b _ => (window_first_argument_hasDerivAt w b).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun b => sieveIntegrand (windowFirstArgument w b-1)) (Icc w.b₀ w.b₃) := by
    intro b hb
    exact (sieveIntegrand_continuousAt (by linarith [(window_first_argument_bounds hw hb).1])).comp_continuousWithinAt
      ((hc.sub continuousOn_const) b hb)
  have hsub : ∀ b ∈ Icc w.b₀ w.b₃, w.τ-b ≠ 0 := by
    intro b hb
    exact (sub_pos.mpr (hb.2.trans_lt (hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau)))).ne'
  have hbeta : ContinuousOn (betaWeight w.τ w.k₂ 1) (Icc w.b₀ w.b₃) := by
    intro b hb
    exact (hasDerivAt_betaWeight
      (hb.2.trans_lt (hw.three_lt_split.trans (hw.split_lt_end.trans hw.end_lt_tau)))
      (by norm_num : (0:ℝ)<1)).continuousAt.continuousWithinAt
  exact ((hi.mul continuousOn_const).mul hbeta).add
    ((window_first_numerator_continuous hw).mul
      (continuousOn_const.div (((continuousOn_const.sub continuousOn_id).pow 2).mul continuousOn_const)
        (fun b hb => mul_ne_zero (pow_ne_zero 2 (hsub b hb)) one_ne_zero)))

theorem window_first_weight_kernel (w : SieveWindow) (b : ℝ) :
    windowFirstWeight w b/b = (1/2:ℝ)*windowFirstKernel w b := by
  dsimp [windowFirstWeight,windowFirstKernel,betaWeight,betaKernel]
  simp only [mul_one,div_eq_mul_inv,mul_inv_rev]
  ring

theorem window_first_weight_integral (w : SieveWindow) :
    (∫ b in w.b₀..w.b₃, windowFirstWeight w b/b) =
      (1/2:ℝ)*(∫ b in w.b₀..w.b₃, windowFirstKernel w b) := by
  simp_rw [window_first_weight_kernel]
  exact intervalIntegral.integral_const_mul _ _

theorem tableWindow_first_weight_prime_bound (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X : ℝ} (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ primeWindow (X^(tableWindow i).b₀) (X^(tableWindow i).b₃),
      windowFirstWeight (tableWindow i) (logRatio X p)/p) ≤
      (1/2:ℝ)*(∫ b in (tableWindow i).b₀..(tableWindow i).b₃, windowFirstKernel (tableWindow i) b)+
        5/((tableWindow i).b₀*Real.log X)^3*windowFirstWeight (tableWindow i) (tableWindow i).b₀ := by
  have hw := tableWindow_admissible i
  have h := exponent_weighted_prime_bound hgreaves hprime (window_base_gt_one hw hX)
    (window_boundaries_positive hw).1 hw.first_lt_three
    (by linarith [tableWindow_z_uniform i hX] : 1000 < X^(tableWindow i).b₀)
    (fun _ hb => window_first_weight_nonneg hw hb) (window_first_weight_antitone hw)
    (fun _ hb => window_first_weight_hasDerivAt hw hb) (window_first_weight_derivative_continuous hw)
  rwa [window_first_weight_integral] at h

end Subcubic
