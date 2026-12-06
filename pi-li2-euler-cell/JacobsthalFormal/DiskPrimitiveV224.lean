import JacobsthalFormal.ZetaLocalLogDerivativeV224
import Mathlib.Analysis.Calculus.SmoothSeries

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

private theorem integrated_monomial_hasDeriv (p : FormalMultilinearSeries ℂ ℂ ℂ)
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
    (fun n w _ => integrated_monomial_hasDeriv p c w n)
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
