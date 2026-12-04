import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Analytic kernel facts used in Lemma 3.3. This module does not claim the
full Abel-summation lower bound, whose Laurent/error inputs remain open. -/
namespace TwinBrunSieve

noncomputable def kernelDenom (θ v : ℝ) := 2*θ+(2-θ)*v
noncomputable def linearWeight (θ v : ℝ) := θ*(2-v)/kernelDenom θ v
noncomputable def linearKernel (θ v : ℝ) := 2/kernelDenom θ v

theorem kernelDenom_pos {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    0 < kernelDenom θ v := by
  unfold kernelDenom
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ2.le) hv]

theorem linearWeight_eq_inverse {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    linearWeight θ v = (1+2*v/(θ*(2-v)))⁻¹ := by
  have hd := kernelDenom_pos hθ hθ2 hv.1
  have hv2 : 2-v ≠ 0 := by linarith [hv.2]
  have he : 1+2*v/(θ*(2-v)) = kernelDenom θ v/(θ*(2-v)) := by
    unfold kernelDenom
    field_simp
    <;> ring
  rw [he, inv_div]
  rfl

theorem linearWeight_bounds {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : 0 < linearWeight θ v ∧ linearWeight θ v ≤ 1 := by
  have hd := kernelDenom_pos hθ hθ2 hv.1
  constructor
  · exact div_pos (mul_pos hθ (by linarith [hv.2])) hd
  · unfold linearWeight
    rw [div_le_iff₀ hd]
    unfold kernelDenom
    nlinarith [hv.1]

/-- The identity at v=0 is intentionally excluded; division by zero in Lean
would make the left side zero while the right side is 1/θ. -/
theorem linearKernel_identity {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 < v) :
    (1-linearWeight θ v)/v = linearKernel θ v := by
  have hd := kernelDenom_pos hθ hθ2 hv.le
  unfold linearWeight linearKernel kernelDenom at *
  field_simp
  <;> ring

theorem linearKernel_bounds {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    0 < linearKernel θ v ∧ linearKernel θ v ≤ 1/θ := by
  have hd := kernelDenom_pos hθ hθ2 hv
  constructor
  · exact div_pos (by norm_num) hd
  · unfold linearKernel
    rw [div_le_div_iff₀ hd hθ]
    unfold kernelDenom
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ2.le) hv]

theorem linearWeight_hasDerivAt {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    HasDerivAt (linearWeight θ) (-4*θ/(kernelDenom θ v)^2) v := by
  have hd := (kernelDenom_pos hθ hθ2 hv).ne'
  have hn := ((hasDerivAt_id v).const_sub 2).const_mul θ
  have he := ((hasDerivAt_id v).const_mul (2-θ)).const_add (2*θ)
  convert hn.div he hd using 1
  simp only [id_eq]
  unfold kernelDenom
  ring

theorem linearWeight_strictAntiOn {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    StrictAntiOn (linearWeight θ) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro v hv
    exact (linearWeight_hasDerivAt hθ hθ2 hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv0 : 0 ≤ v := le_of_lt (by simpa using hv)
    rw [(linearWeight_hasDerivAt hθ hθ2 hv0).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (kernelDenom_pos hθ hθ2 hv0))

theorem linearKernel_antiderivative {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    HasDerivAt (fun v => 2/(2-θ)*Real.log (kernelDenom θ v)) (linearKernel θ v) v := by
  have hd := (kernelDenom_pos hθ hθ2 hv).ne'
  have hne : 2-θ ≠ 0 := by linarith
  have he := ((hasDerivAt_id v).const_mul (2-θ)).const_add (2*θ)
  convert (he.log hd).const_mul (2/(2-θ)) using 1
  simp only [id_eq]
  unfold linearKernel kernelDenom at *
  field_simp

theorem linearKernel_integral {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    (∫ v in (0 : ℝ)..1, linearKernel θ v) =
      2/(2-θ)*Real.log ((2+θ)/(2*θ)) := by
  have hc : ContinuousOn (linearKernel θ) (Set.Icc (0 : ℝ) 1) := by
    apply continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
    intro v hv
    exact (kernelDenom_pos hθ hθ2 hv.1).ne'
  have hi : IntervalIntegrable (linearKernel θ) MeasureTheory.volume (0 : ℝ) 1 :=
    hc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => linearKernel_antiderivative hθ hθ2
      (show 0 ≤ v from (show v ∈ Set.Icc (0 : ℝ) 1 by simpa using hv).1)) hi
  have he1 : kernelDenom θ 1 = 2+θ := by unfold kernelDenom; ring
  have he0 : kernelDenom θ 0 = 2*θ := by simp [kernelDenom]
  rw [he1, he0] at he
  rw [he, Real.log_div (by positivity : (2 : ℝ)+θ ≠ 0)
    (by positivity : (2 : ℝ)*θ ≠ 0)]
  ring

/-- Algebraic cutoff monotonicity needed to pass from floor Q to real Q. -/
theorem cutoff_ratio_mono {q R S : ℝ} (hq : 0 < q) (hqR : q ≤ R) (hRS : R ≤ S) :
    R^2/(2*R-q) ≤ S^2/(2*S-q) := by
  have hR : 0 < 2*R-q := by linarith
  have hS : 0 < 2*S-q := by linarith
  rw [div_le_div_iff₀ hR hS]
  have hb : 0 ≤ 2*R*S-q*(R+S) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (show 0 ≤ S by linarith),
      mul_nonneg (show 0 ≤ S-q by linarith) (show 0 ≤ R by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hRS) hb]

end TwinBrunSieve
