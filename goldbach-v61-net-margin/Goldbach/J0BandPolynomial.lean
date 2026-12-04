import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rational certificate valid throughout 2 <= X <= 3. This module proves
the numerical inequality independently of any reciprocal-prime assumptions. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem log_three_upper_11_10 : Real.log (3 : ℝ) ≤ 11/10 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).mpr
  have h1 := Real.exp_one_gt_d9.le
  have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/10)
  have hm := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 1+1/10+(1/10)^2/2)
    (Real.exp_pos 1).le
  rw [show (11/10 : ℝ) = 1+1/10 by norm_num, Real.exp_add]
  norm_num at hm
  linarith

theorem log_le_third_tangent {X : ℝ} (hX : 0 < X) : Real.log X ≤ X/3+1/10 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hX (by norm_num : (0 : ℝ) < 3))
  rw [Real.log_div hX.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h
  have h3 := log_three_upper_11_10
  linarith

def j0BandLeading (X : ℝ) : ℝ :=
  (6311570/100000000)*X^2-
    (6311729/100000000)*(2*X^2*(X/3+1/10)-3*X^2+4*X-1)-
    (1/50)*(6311729/100000000)*(X-1)^2

def j0BandLinear (X : ℝ) : ℝ :=
  (51636958/100000000)*X-
    (51647055/100000000)*(2*X*(X/3+1/10)-2*X+2)-
    (1/50)*(51647055/100000000)*(X-1)

def j0BandConstant (X : ℝ) : ℝ :=
  48120/100000-51/50-2*(56956/100000)*(X/3+1/10)-(1/50)*(56956/100000)

theorem j0BandLeading_lower {X : ℝ} (h2 : 2 ≤ X) (h3 : X ≤ 3) :
    (17/100 : ℝ) ≤ j0BandLeading X := by
  have h := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
  have h' := mul_nonneg (sq_nonneg (X-2)) (sub_nonneg.mpr h3)
  unfold j0BandLeading
  nlinarith

theorem j0BandLinear_lower {X : ℝ} (h2 : 2 ≤ X) (h3 : X ≤ 3) :
    (9/50 : ℝ) ≤ j0BandLinear X := by
  have h := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
  unfold j0BandLinear
  nlinarith

theorem j0BandConstant_lower {X : ℝ} (h3 : X ≤ 3) : -2 ≤ j0BandConstant X := by
  unfold j0BandConstant
  linarith

def j0BandRawLower (L X e E : ℝ) : ℝ :=
  (6311570/100000000)*(X*L)^2+(51636958/100000000)*(X*L)+48120/100000-E-
  ((6311729/100000000)*L^2*(2*X^2*Real.log X-3*X^2+4*X-1)+
    (51647055/100000000)*L*(2*X*Real.log X-2*X+2)+2*(56956/100000)*Real.log X+
    e*((6311729/100000000)*((X-1)*L)^2+(51647055/100000000)*((X-1)*L)+56956/100000))

theorem j0BandRawLower_ge_polynomial {L X e E : ℝ}
    (hL : 0 ≤ L) (h2 : 2 ≤ X) (he : e ≤ 1/50) (hE : E ≤ 51/50) :
    j0BandLeading X*L^2+j0BandLinear X*L+j0BandConstant X ≤ j0BandRawLower L X e E := by
  have hX0 : 0 ≤ X := by linarith
  have hXm1 : 0 ≤ X-1 := by linarith
  have hlog := log_le_third_tangent (by linarith : 0 < X)
  have hlogfactor : 0 ≤ (6311729/100000000 : ℝ)*L^2*(2*X^2)+
      (51647055/100000000 : ℝ)*L*(2*X)+2*(56956/100000) := by positivity
  have hmoment := mul_le_mul_of_nonneg_left hlog hlogfactor
  have herrorfactor : 0 ≤ (6311729/100000000 : ℝ)*((X-1)*L)^2+
      (51647055/100000000 : ℝ)*((X-1)*L)+56956/100000 := by positivity
  have herr := mul_le_mul_of_nonneg_right he herrorfactor
  unfold j0BandLeading j0BandLinear j0BandConstant j0BandRawLower
  nlinarith

theorem j0BandRawLower_ge_simple {L X e E : ℝ}
    (hL : 0 ≤ L) (h2 : 2 ≤ X) (h3 : X ≤ 3) (he : e ≤ 1/50) (hE : E ≤ 51/50) :
    (17/100)*L^2+(9/50)*L-2 ≤ j0BandRawLower L X e E := by
  have ha := mul_le_mul_of_nonneg_right (j0BandLeading_lower h2 h3) (sq_nonneg L)
  have hb := mul_le_mul_of_nonneg_right (j0BandLinear_lower h2 h3) hL
  have hc := j0BandConstant_lower h3
  have h := j0BandRawLower_ge_polynomial hL h2 he hE
  linarith

theorem j0BandRawLower_sixth {L X e E : ℝ}
    (hL : 12 ≤ L) (h2 : 2 ≤ X) (h3 : X ≤ 3) (he : e ≤ 1/50) (hE : E ≤ 51/50) :
    L^2/6 ≤ j0BandRawLower L X e E := by
  have h := j0BandRawLower_ge_simple (by linarith : 0 ≤ L) h2 h3 he hE
  have hs : (144 : ℝ) ≤ L^2 := by nlinarith
  nlinarith

theorem quartic_mass_budget_le_eight {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 111/50) :
    (51/50 : ℝ)*(v+v^2/2+v^3/6+v^4/24) ≤ 8 := by
  have h2 := pow_le_pow_left₀ hv0 hv 2
  have h3 := pow_le_pow_left₀ hv0 hv 3
  have h4 := pow_le_pow_left₀ hv0 hv 4
  nlinarith

end ArithmeticSupports
end Goldbach
