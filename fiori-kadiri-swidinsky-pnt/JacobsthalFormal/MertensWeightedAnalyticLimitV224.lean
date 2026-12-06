import JacobsthalFormal.PrimeThetaWeightedTailV224
import JacobsthalFormal.MertensWeightedTailKernelsV224
import JacobsthalFormal.PrimeThetaRealV216

/-! An unconditional limit and quantitative tail for the actual weighted
prime remainder. Identification with the separately series-defined weighted
Mertens constant remains a distinct obligation. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

theorem primeThetaSummatory_eq_cumulative (t : ℝ) :
    primeThetaSummatory t = supportCumulative primeThetaWeight t := by
  rw [primeThetaWeight_cumulative]
  rfl

private theorem weighted_window {a b : ℝ} (hab : a ≤ b) :
    supportCumulative primeLogWeight b-supportCumulative primeLogWeight a =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/(k:ℝ))*primeThetaWeight k := by
  have hfloor := Nat.floor_le_floor hab
  have he : Finset.Icc 0 ⌊b⌋₊ = Finset.Icc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'
    omega
  unfold supportCumulative
  rw [he, Finset.sum_union hd, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k _
  unfold primeLogWeight primeThetaWeight
  split_ifs <;> ring

private theorem reciprocal_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => 1/x) (-1/t^2) t := by
  convert (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht using 1
  · funext x
    rfl
  · simp

/-- Exact finite Abel identity, retaining real endpoint errors. -/
theorem mertensWeightedRemainder_theta_identity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mertensWeightedRemainder b-mertensWeightedRemainder a =
      (primeThetaSummatory b/b-1)-(primeThetaSummatory a/a-1)+
        ∫ t in a..b, primeThetaWeightedError t := by
  have hb : 0 < b := ha.trans_le hab
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun x : ℝ => 1/x) t :=
    fun t ht => (reciprocal_deriv (by linarith [ht.1] : t ≠ 0)).differentiableAt
  have hdf : ContinuousOn (deriv (fun x : ℝ => 1/x)) (Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => -1/t^2) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => by
        change t^2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.1]))
    apply hc.congr
    intro t ht
    exact (reciprocal_deriv (by linarith [ht.1] : t ≠ 0)).deriv
  have h := support_abel_error_identity primeThetaWeight (G := fun t => t)
    ha.le hab hf (fun t _ => differentiableAt_id) hdf (by simpa using continuousOn_const)
  have hi0 : (∫ t in a..b, (1/t)*deriv (fun x : ℝ => x) t) = Real.log b-Real.log a := by
    simp only [deriv_id'', mul_one]
    exact integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        simpa only [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
      ((continuousOn_const.div continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        change t ≠ 0
        linarith [ht.1])).intervalIntegrable)
  have hi : (∫ t in a..b, deriv (fun x : ℝ => 1/x) t*
      (supportCumulative primeThetaWeight t-t)) = -(∫ t in a..b, primeThetaWeightedError t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(reciprocal_deriv (by linarith [ht.1] : t ≠ 0)).deriv,
      ← primeThetaSummatory_eq_cumulative]
    unfold primeThetaWeightedError
    ring
  rw [hi0, hi, ← primeThetaSummatory_eq_cumulative, ← primeThetaSummatory_eq_cumulative,
    ← weighted_window hab] at h
  have heA : (1/a)*(primeThetaSummatory a-a) = primeThetaSummatory a/a-1 := by
    field_simp [ha.ne']
  have heB : (1/b)*(primeThetaSummatory b-b) = primeThetaSummatory b/b-1 := by
    field_simp [hb.ne']
  rw [heA, heB] at h
  unfold mertensWeightedRemainder
  linarith

/-- A convergent-integral definition of the weighted prime-sum limit.
Its equality to mertensWeightedConstant is not assumed. -/
def mertensWeightedAnalyticConstant : ℝ :=
  mertensWeightedRemainder (2*Real.exp 1)-
    (primeThetaSummatory (2*Real.exp 1)/(2*Real.exp 1)-1)+
      ∫ t in Ioi (2*Real.exp 1), primeThetaWeightedError t

theorem mertensWeightedRemainder_tendsto_analyticConstant :
    Tendsto mertensWeightedRemainder atTop (𝓝 mertensWeightedAnalyticConstant) := by
  have he : Tendsto (fun x : ℝ => primeThetaSummatory x/x-1) atTop (𝓝 0) := by
    simpa using primeThetaSummatory_div_tendsto_one.sub_const 1
  have hi := intervalIntegral_tendsto_integral_Ioi (2*Real.exp 1)
    (primeThetaWeightedError_integrable (a := 2*Real.exp 1) le_rfl) tendsto_id
  have h := ((he.sub_const (primeThetaSummatory (2*Real.exp 1)/(2*Real.exp 1)-1)).add hi).const_add
    (mertensWeightedRemainder (2*Real.exp 1))
  have heq : (fun b : ℝ => mertensWeightedRemainder (2*Real.exp 1)+
      ((primeThetaSummatory b/b-1)-(primeThetaSummatory (2*Real.exp 1)/(2*Real.exp 1)-1)+
        ∫ t in (2*Real.exp 1)..b, primeThetaWeightedError t)) =ᶠ[atTop] mertensWeightedRemainder := by
    filter_upwards [eventually_ge_atTop (2*Real.exp 1)] with b hb
    have h := mertensWeightedRemainder_theta_identity (by positivity : 0 < 2*Real.exp 1) hb
    linarith
  have h' := h.congr' heq
  convert h' using 1
  congr 1
  unfold mertensWeightedAnalyticConstant
  ring

/-- The remaining weighted error is exactly an endpoint term minus the actual tail. -/
theorem mertensWeightedRemainder_analytic_tail_identity {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    mertensWeightedRemainder a-mertensWeightedAnalyticConstant =
      (primeThetaSummatory a/a-1)-∫ t in Ioi a, primeThetaWeightedError t := by
  have hleft := mertensWeightedRemainder_tendsto_analyticConstant.sub_const (mertensWeightedRemainder a)
  have hright := ((primeThetaSummatory_div_tendsto_one.sub_const 1).sub_const
    (primeThetaSummatory a/a-1)).add
    (intervalIntegral_tendsto_integral_Ioi a (primeThetaWeightedError_integrable ha) tendsto_id)
  have heq : (fun b : ℝ => mertensWeightedRemainder b-mertensWeightedRemainder a) =ᶠ[atTop]
      (fun b => (primeThetaSummatory b/b-1)-(primeThetaSummatory a/a-1)+
        ∫ t in a..b, primeThetaWeightedError t) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact mertensWeightedRemainder_theta_identity (by have := Real.exp_pos 1; linarith) hb
  have h := tendsto_nhds_unique (hleft.congr' heq) hright
  linarith

/-- Quantitative convergence of the actual weighted prime sum, with no assumed rate. -/
theorem mertensWeightedRemainder_analytic_error_bound {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a-mertensWeightedAnalyticConstant| ≤
      primeThetaLogDecayConstant/(Real.log (a/2))^3+
        primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) := by
  rw [mertensWeightedRemainder_analytic_tail_identity ha]
  exact (abs_sub _ _).trans (add_le_add (primeThetaSummatory_log_cube_decay ha)
    (primeThetaWeightedError_tail_bound ha))

end
end JacobsthalFormal
