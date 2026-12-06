import JacobsthalFormal.MangoldtLocalEnvelopeV224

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
