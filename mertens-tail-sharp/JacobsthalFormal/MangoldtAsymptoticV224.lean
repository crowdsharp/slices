import JacobsthalFormal.MangoldtUnsmoothedErrorV224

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
