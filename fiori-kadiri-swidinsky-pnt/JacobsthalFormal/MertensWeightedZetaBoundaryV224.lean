import JacobsthalFormal.MertensWeightedDirichletV224
import JacobsthalFormal.MertensDirichletBoundaryV224
import JacobsthalFormal.ZetaEulerContinuationV224
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Evaluation of the log-weighted prime Dirichlet boundary from the actual
zeta pole and the convergent higher-prime-power correction. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

theorem mertensDirichletZeta_ofReal {s : ℝ} (hs : 1 < s) :
    (mertensDirichletZeta s:ℂ) = riemannZeta (s:ℂ) := by
  rw [mertensDirichletZeta_shift hs, Complex.ofReal_tsum,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

def mertensZetaPoleReal (s : ℝ) : ℝ := (zetaPoleRemoved (s:ℂ)).re

theorem mertensZetaPoleReal_hasDeriv (s : ℝ) :
    HasDerivAt mertensZetaPoleReal (deriv zetaPoleRemoved (s:ℂ)).re s :=
  (zetaPoleRemoved_differentiable (s:ℂ)).hasDerivAt.real_of_complex

theorem mertensZetaPoleReal_one : mertensZetaPoleReal 1 = 1 := by
  simp [mertensZetaPoleReal, zetaPoleRemoved]

theorem mertensZetaPoleReal_right {s : ℝ} (hs : 1 < s) :
    mertensZetaPoleReal s = (s-1)*mertensDirichletZeta s := by
  have hn : (s:ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
  rw [mertensZetaPoleReal, zetaPoleRemoved, Function.update_of_ne hn,
    ← mertensDirichletZeta_ofReal hs]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, zero_mul, sub_zero]

theorem mertensZetaPoleReal_deriv_continuous : Continuous (deriv mertensZetaPoleReal) := by
  have hg : AnalyticOnNhd ℂ zetaPoleRemoved univ :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have hd : Differentiable ℂ (deriv zetaPoleRemoved) :=
    fun z => (hg.deriv z (mem_univ z)).differentiableAt
  have hc := Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  apply hc.congr
  intro s
  exact (mertensZetaPoleReal_hasDeriv s).deriv.symm

/-- The regular part of zeta gives the derivative of its pole-removed function at one. -/
theorem mertensZetaPoleReal_deriv_one : deriv mertensZetaPoleReal 1 = Real.eulerMascheroniConstant := by
  have hd := ((mertensZetaPoleReal_hasDeriv 1).differentiableAt).hasDerivAt
  have hl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (1:ℝ))
  have heq : slope mertensZetaPoleReal 1 =ᶠ[𝓝[>] (1:ℝ)]
      (fun s => mertensDirichletZeta s-1/(s-1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < s := hs
    rw [slope_def_field, mertensZetaPoleReal_one, mertensZetaPoleReal_right hs']
    field_simp [sub_ne_zero.mpr (ne_of_gt hs')] <;> ring
  exact tendsto_nhds_unique (hl.congr' heq) mertensDirichletZeta_regularized_tendsto

theorem mertensZetaPoleReal_log_right {s : ℝ} (hs : 1 < s) :
    Real.log (mertensZetaPoleReal s) = Real.log (s-1)+mertensPrimeDirichletSum s+
      ∑' p, mertensDirichletCorrection s p := by
  rw [mertensZetaPoleReal_right hs, Real.log_mul (sub_pos.mpr hs).ne'
    (mertensDirichletZeta_pos hs).ne', mertensDirichletZeta_log hs]
  ring

/-- Differentiate the actual Euler identity after removing the simple pole. -/
theorem mertensWeightedDirichlet_regularized_identity {s : ℝ} (hs : 1 < s) :
    mertensWeightedDirichletSum s-1/(s-1) =
      -deriv mertensZetaPoleReal s/mertensZetaPoleReal s-
        ∑' p, mertensDirichletWeightedCorrection s p := by
  have hn : mertensZetaPoleReal s ≠ 0 := by
    rw [mertensZetaPoleReal_right hs]
    exact mul_ne_zero (sub_pos.mpr hs).ne' (mertensDirichletZeta_pos hs).ne'
  have hf := ((mertensZetaPoleReal_hasDeriv s).differentiableAt.hasDerivAt).log hn
  have hg := (((hasDerivAt_id s).sub_const 1).log (sub_pos.mpr hs).ne').add
    (mertensPrimeDirichletSum_hasDeriv hs)
  have hh := hg.add (mertensDirichletCorrection_tsum_hasDeriv hs)
  have he : (fun t => Real.log (mertensZetaPoleReal t)) =ᶠ[𝓝 s]
      (fun t => Real.log (t-1)+mertensPrimeDirichletSum t+∑' p, mertensDirichletCorrection t p) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (1:ℝ) from hs)] with t ht
    exact mertensZetaPoleReal_log_right ht
  have h := hf.unique (hh.congr_of_eventuallyEq he)
  dsimp only [id_eq] at h
  rw [neg_div]
  linarith only [h]

/-- Independent evaluation of the regularized weighted Dirichlet boundary. -/
theorem mertensWeightedDirichlet_boundary_seriesConstant :
    Tendsto (fun s : ℝ => mertensWeightedDirichletSum s-1/(s-1)) (𝓝[>] 1)
      (𝓝 mertensWeightedConstant) := by
  have hc : Continuous mertensZetaPoleReal :=
    continuous_iff_continuousAt.mpr (fun s => (mertensZetaPoleReal_hasDeriv s).continuousAt)
  have hn : mertensZetaPoleReal 1 ≠ 0 := by rw [mertensZetaPoleReal_one]; norm_num
  have hq : Tendsto (fun s => -deriv mertensZetaPoleReal s/mertensZetaPoleReal s)
      (𝓝[>] 1) (𝓝 (-deriv mertensZetaPoleReal 1/mertensZetaPoleReal 1)) :=
    (mertensZetaPoleReal_deriv_continuous.continuousAt.neg.div hc.continuousAt hn).mono_left
      nhdsWithin_le_nhds
  have hQ := ((mertensDirichletWeightedCorrection_tsum_continuousOn.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self)
  have h := hq.sub hQ
  simp only [mertensZetaPoleReal_deriv_one, mertensZetaPoleReal_one, div_one,
    ContinuousWithinAt, mertensDirichletWeightedCorrection_one] at h
  change Tendsto _ _ (𝓝 mertensWeightedConstant) at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mertensWeightedDirichlet_regularized_identity hs).symm

theorem mertensWeightedDirichlet_boundary_seriesConstant_zero :
    Tendsto (fun ε : ℝ => mertensWeightedDirichletSum (1+ε)-1/ε) (𝓝[>] 0)
      (𝓝 mertensWeightedConstant) := by
  have ht : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.const_add (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 1 < 1+ε
      change 0 < ε at hε
      linarith
  simpa only [Function.comp_def, add_sub_cancel_left] using
    mertensWeightedDirichlet_boundary_seriesConstant.comp ht

end
end JacobsthalFormal
