import TwinBrunSieve.DivisorSubunitEnvelope
import TwinBrunSieve.DivisorFiniteCertificate
import TwinBrunSieve.StieltjesNumericCertificate

namespace TwinBrunSieve.Certificate76
/-- Exact logarithmic change of variable in the empty divisor-sum range. -/
theorem divisorLogError_subunit_identity {x : ℝ} (hx : x < 1) (b c : ℝ) :
    divisorLogError b c x =
      -((-Real.log x)^2/2-b*(-Real.log x)+c) := by
  rw [divisorLogError, weightedDivisorSum_eq_zero_below_one hx]
  unfold divisorLogPolynomial
  push_cast
  ring

/-- Both signs of the scaled quadratic are controlled for every y ≥ 0. -/
theorem divisorSubunit_euler_quadratic_bound {c y : ℝ} (hy : 0 ≤ y)
    (hc : (239/500 : ℝ) ≤ c ∧ c ≤ 47881/10^5) :
    |(y^2/2-(2*Real.eulerMascheroniConstant)*y+c)*Real.exp (-(2/5)*y)| ≤
      (10503/10000 : ℝ) := by
  have hg := euler_gamma_enclosure
  have hbL : (11544313/10^7 : ℝ) ≤ 2*Real.eulerMascheroniConstant := by linarith
  have hbU : 2*Real.eulerMascheroniConstant ≤ (231/200 : ℝ) := by linarith
  have hb0 : 0 ≤ 2*Real.eulerMascheroniConstant := by linarith
  have hqU : y^2/2-(2*Real.eulerMascheroniConstant)*y+c ≤ divisorSubunitQuadratic y := by
    unfold divisorSubunitQuadratic
    nlinarith [mul_nonneg (sub_nonneg.mpr hbL) hy]
  have hqL : -(1/5 : ℝ) ≤ y^2/2-(2*Real.eulerMascheroniConstant)*y+c := by
    have hsq := (sq_le_sq₀ hb0 (by norm_num : (0 : ℝ) ≤ 231/200)).mpr hbU
    nlinarith [sq_nonneg (y-2*Real.eulerMascheroniConstant)]
  have he0 := (Real.exp_pos (-(2/5)*y)).le
  have he1 : Real.exp (-(2/5)*y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hUpper := (mul_le_mul_of_nonneg_right hqU he0).trans (divisorSubunitEnvelope_bound hy)
  have hLower := mul_le_mul_of_nonneg_right hqL he0
  exact abs_le.mpr ⟨by nlinarith, hUpper⟩

/-- The target bound over the full interval 0 < x < 1, including x → 0. -/
theorem divisorLogError_subunit_target {x c : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hc : (239/500 : ℝ) ≤ c ∧ c ≤ 47881/10^5) :
    |divisorLogError (2*Real.eulerMascheroniConstant) c x| ≤
      (10503/10000)*x^(-(2/5 : ℝ)) := by
  have hy : 0 ≤ -Real.log x := by linarith [Real.log_neg hx0 hx1]
  have h := divisorSubunit_euler_quadratic_bound hy hc
  have hn : |divisorLogError (2*Real.eulerMascheroniConstant) c x| *x^(2/5 : ℝ) ≤
      (10503/10000 : ℝ) := by
    rw [divisorLogError_subunit_identity hx1,abs_neg,Real.rpow_def_of_pos hx0]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h
    convert h using 1 <;> congr 2 <;> ring
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr hn

/-- The actual divisor error is now bounded at every positive cutoff below 8. -/
theorem divisorLogError_below_eight_target {x c : ℝ} (hx0 : 0 < x) (hx8 : x < 8)
    (hc : (239/500 : ℝ) ≤ c ∧ c ≤ 47881/10^5) :
    |divisorLogError (2*Real.eulerMascheroniConstant) c x| ≤
      (10503/10000)*x^(-(2/5 : ℝ)) := by
  by_cases hx1 : x < 1
  · exact divisorLogError_subunit_target hx0 hx1 hc
  · exact divisorLogError_finite_range_target (by linarith) hx8
      ⟨by linarith [hc.1],by linarith [hc.2]⟩

/-- The familiar proposed γ₁ interval implies the required c interval.
This is a conditional implication, not a proof that γ₁ lies in that interval. -/
theorem divisor_constant_box_of_stieltjes_box {g : ℝ}
    (hg : -(728159/10^7 : ℝ) ≤ g ∧ g ≤ -(728158/10^7)) :
    (239/500 : ℝ) ≤ Real.eulerMascheroniConstant^2-2*g ∧
      Real.eulerMascheroniConstant^2-2*g ≤ 47881/10^5 := by
  have h := euler_gamma_enclosure
  have hsL := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 57721565/10^8)
    (by linarith : 0 ≤ Real.eulerMascheroniConstant)).mpr h.1.le
  have hsU := (sq_le_sq₀ (by linarith : 0 ≤ Real.eulerMascheroniConstant)
    (by norm_num : (0 : ℝ) ≤ 57721568/10^8)).mpr h.2.le
  constructor <;> nlinarith

/-- Canonical constant term of the weighted-divisor asymptotic polynomial. -/
noncomputable def divisorStieltjesConstant : ℝ :=
  Real.eulerMascheroniConstant^2-2*firstStieltjesConstant

theorem divisorStieltjesConstant_numeric :
    (239/500 : ℝ) ≤ divisorStieltjesConstant ∧ divisorStieltjesConstant ≤ 47881/10^5 :=
  divisor_constant_box_of_stieltjes_box firstStieltjesConstant_numeric

/-- No coefficient enclosure remains as an assumption in the small range. -/
theorem actual_divisor_error_below_eight {x : ℝ} (hx0 : 0 < x) (hx8 : x < 8) :
    |divisorLogError (2*Real.eulerMascheroniConstant) divisorStieltjesConstant x| ≤
      (10503/10000)*x^(-(2/5 : ℝ)) :=
  divisorLogError_below_eight_target hx0 hx8 divisorStieltjesConstant_numeric

end TwinBrunSieve.Certificate76
