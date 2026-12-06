import JacobsthalFormal.MertensWeightedLaplaceV224

/-! A dominated Abelian comparison for the actual weighted prime remainder.
The limit from Pass128 determines the regularized Dirichlet boundary value. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section

private theorem weight_nonneg (p : ℕ) : 0 ≤ primeLogWeight p := by
  unfold primeLogWeight
  split_ifs with hp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Nat.cast_nonneg p)
  · rfl

private theorem cumulative_nonneg (t : ℝ) : 0 ≤ supportCumulative primeLogWeight t :=
  Finset.sum_nonneg (fun p _ => weight_nonneg p)

private theorem cumulative_monotone : Monotone (supportCumulative primeLogWeight) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab)) (fun p _ _ => weight_nonneg p)

def mertensWeightedAbelianMajorant : ℝ :=
  supportCumulative primeLogWeight (2*Real.exp 1)+|mertensWeightedAnalyticConstant|+
    |Real.log (2*Real.exp 1)|+6*primeThetaLogDecayConstant+1

/-- The actual centered weighted sum is bounded on the complete domain t>=1. -/
theorem mertensWeightedRemainder_global_bound {t : ℝ} (ht : 1 ≤ t) :
    |mertensWeightedRemainder t-mertensWeightedAnalyticConstant| ≤ mertensWeightedAbelianMajorant := by
  have hS := cumulative_nonneg (2*Real.exp 1)
  have hD := abs_nonneg mertensWeightedAnalyticConstant
  have hL := abs_nonneg (Real.log (2*Real.exp 1))
  have hC := primeThetaLogDecayConstant_pos
  by_cases hb : 2*Real.exp 1 ≤ t
  · have hlog : 1 ≤ Real.log t := by
      have h : Real.exp 1 ≤ t := by have := Real.exp_pos 1; linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h
    have h := (mertensWeightedRemainder_analytic_error_bound hb)
    have hL2 : 1 ≤ Real.log (t/2) := by
      have h : Real.exp 1 ≤ t/2 := by linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h
    have h1 := div_le_self (show 0 ≤ primeThetaLogDecayConstant by positivity) (one_le_pow₀ hL2 : 1 ≤ (Real.log (t/2))^3)
    have h2 := div_le_self (show 0 ≤ primeThetaLogDecayConstant by positivity)
      (show 1 ≤ 2*(Real.log (t/2))^2 by nlinarith [one_le_pow₀ hL2 (n := 2)])
    unfold mertensWeightedAbelianMajorant
    linarith
  · have hst := cumulative_nonneg t
    have hsu := cumulative_monotone (le_of_not_ge hb)
    have hlt := Real.log_nonneg ht
    have hlu := Real.log_le_log (by linarith : 0 < t) (le_of_not_ge hb)
    have h := (abs_sub (supportCumulative primeLogWeight t-Real.log t)
      mertensWeightedAnalyticConstant).trans
      (add_le_add (abs_sub (supportCumulative primeLogWeight t) (Real.log t)) le_rfl)
    rw [abs_of_nonneg hst, abs_of_nonneg hlt] at h
    unfold mertensWeightedRemainder mertensWeightedAbelianMajorant
    linarith [le_abs_self (Real.log (2*Real.exp 1))]

def mertensWeightedLaplaceError (ε x : ℝ) : ℝ :=
  mertensWeightedRemainder (Real.exp (x/ε))-mertensWeightedAnalyticConstant

theorem mertensWeightedLaplaceError_measurable (ε : ℝ) : Measurable (mertensWeightedLaplaceError ε) :=
  (mertensWeightedRemainder_measurable.comp
    (Real.measurable_exp.comp (measurable_id.div_const ε))).sub measurable_const

theorem mertensWeightedLaplaceError_bound {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    |mertensWeightedLaplaceError ε x| ≤ mertensWeightedAbelianMajorant :=
  mertensWeightedRemainder_global_bound (Real.one_le_exp (div_pos hx hε).le)

theorem mertensWeightedLaplaceError_integrable {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => mertensWeightedLaplaceError ε x*Real.exp (-x)) (Ioi 0) := by
  apply ((mertens_exp_neg_integrable 0).const_mul mertensWeightedAbelianMajorant).mono'
    ((mertensWeightedLaplaceError_measurable ε).mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖mertensWeightedLaplaceError ε x*Real.exp (-x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mertensWeightedLaplaceError_bound hε hx) (Real.exp_pos _).le

theorem mertensWeightedLaplaceError_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => mertensWeightedLaplaceError ε x) (𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun ε : ℝ => x/ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have h := (mertensWeightedRemainder_tendsto_analyticConstant.comp
    (Real.tendsto_exp_atTop.comp hy)).sub_const mertensWeightedAnalyticConstant
  simpa only [Function.comp_def, mertensWeightedLaplaceError, sub_self] using h

theorem mertensWeightedLaplaceError_integral_tendsto :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, mertensWeightedLaplaceError ε x*Real.exp (-x))
      (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun x => mertensWeightedLaplaceError ε x*Real.exp (-x)) (volume.restrict (Ioi 0)) :=
    fun ε => ((mertensWeightedLaplaceError_measurable ε).mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖mertensWeightedLaplaceError ε x*Real.exp (-x)‖ ≤ mertensWeightedAbelianMajorant*Real.exp (-x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mertensWeightedLaplaceError_bound hε hx) (Real.exp_pos _).le
  have hl : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ε : ℝ => mertensWeightedLaplaceError ε x*Real.exp (-x)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [zero_mul] using (mertensWeightedLaplaceError_tendsto hx).mul_const (Real.exp (-x))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => mertensWeightedAbelianMajorant*Real.exp (-x))
    (Eventually.of_forall hm) hb
    ((mertens_exp_neg_integrable 0).const_mul mertensWeightedAbelianMajorant) hl

private theorem first_moment_integrable :
    IntegrableOn (fun x : ℝ => x*Real.exp (-x)) (Ioi 0) := by
  simpa only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, mul_comm] using
    Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 2)

private theorem first_moment_integral : (∫ x : ℝ in Ioi 0, x*Real.exp (-x)) = 1 := by
  have h := Real.Gamma_eq_integral (by norm_num : (0:ℝ) < 2)
  norm_num [mul_comm] at h
  exact h.symm

theorem mertensWeightedDirichlet_regularized_laplace {ε : ℝ} (hε : 0 < ε) :
    mertensWeightedDirichletSum (1+ε)-1/ε = mertensWeightedAnalyticConstant+
      ∫ x : ℝ in Ioi 0, mertensWeightedLaplaceError ε x*Real.exp (-x) := by
  have he : (fun x : ℝ => supportCumulative primeLogWeight (Real.exp (x/ε))*Real.exp (-x)) =
      (fun x => (mertensWeightedLaplaceError ε x*Real.exp (-x)+
        mertensWeightedAnalyticConstant*Real.exp (-x))+(x*Real.exp (-x))/ε) := by
    funext x
    dsimp [mertensWeightedLaplaceError, mertensWeightedRemainder]
    rw [Real.log_exp]
    ring
  have hc := (mertens_exp_neg_integrable 0).const_mul mertensWeightedAnalyticConstant
  have hi := mertensWeightedLaplaceError_integrable hε
  have hsplit := integral_add (hi.add hc) (first_moment_integrable.div_const ε)
  have hsplit2 := integral_add hi hc
  simp only [Pi.add_apply] at hsplit hsplit2
  rw [mertensWeightedDirichlet_laplace_identity hε, he, hsplit, hsplit2,
    MeasureTheory.integral_const_mul, integral_div, first_moment_integral, integral_exp_neg_Ioi]
  simp only [neg_zero, Real.exp_zero, mul_one]
  ring

/-- The unsmoothed weighted limit determines the regularized Dirichlet limit. -/
theorem mertensWeightedDirichlet_boundary_analyticConstant :
    Tendsto (fun ε : ℝ => mertensWeightedDirichletSum (1+ε)-1/ε) (𝓝[>] 0)
      (𝓝 mertensWeightedAnalyticConstant) := by
  have h := mertensWeightedLaplaceError_integral_tendsto.const_add mertensWeightedAnalyticConstant
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mertensWeightedDirichlet_regularized_laplace hε).symm

end
end JacobsthalFormal
