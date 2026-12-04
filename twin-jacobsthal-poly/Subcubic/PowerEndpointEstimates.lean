import Subcubic.SquareContainment
import Subcubic.StatementChecks
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform elementary estimates for the real interval endpoints. The final
1e-14 allowance is proved using coarser intermediate inequalities than the
manuscript; no numerical approximation or new analytic input is assumed. -/
namespace Subcubic

theorem power_increment_upper {x β : ℝ} (hx : 0 < x) (hβ : 1 ≤ β) :
    (x+1)^β-x^β ≤ β*(x+1)^(β-1) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^β)
    (fun t : ℝ => β*t^(β-1)) (show x<x+1 by linarith)
    (fun t _ => (Real.hasDerivAt_rpow_const (Or.inr hβ)).continuousAt.continuousWithinAt)
    (fun t _ => Real.hasDerivAt_rpow_const (Or.inr hβ))
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith [hc.1] : 0 ≤ c) hc.2.le (by linarith : 0 ≤ β-1))
    (by linarith : 0 ≤ β)
  have he' : β*c^(β-1)=(x+1)^β-x^β := by simpa using he
  rwa [he'] at hm

theorem power_derivative_growth {x β : ℝ} (hx : 1 ≤ x) (_hβ : 1 ≤ β) (hβhi : β ≤ 3) :
    (x+1)^(β-1) ≤ x^(β-1)*(1+1/x)^2 := by
  have hxpos : 0 < x := by linarith
  have hid : x+1=x*(1+1/x) := by field_simp
  rw [hid, Real.mul_rpow hxpos.le (by positivity : 0 ≤ 1+1/x)]
  have hh := Real.rpow_le_rpow_of_exponent_le
    (by have := one_div_nonneg.mpr hxpos.le; linarith : 1 ≤ 1+1/x)
    (show β-1 ≤ (2 : ℝ) by linarith)
  rw [Real.rpow_two] at hh
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hxpos.le _)

theorem small_inverse_of_large_base {x : ℝ} (hx : (7*10^16 : ℝ) < x) :
    0 < 1/x ∧ 1/x < (1/10^16 : ℝ) := by
  have hxpos : 0 < x := by linarith
  refine ⟨one_div_pos.mpr hxpos, ?_⟩
  apply (div_lt_iff₀ hxpos).mpr
  norm_num
  linarith

theorem squared_step_bound {x : ℝ} (hx : (7*10^16 : ℝ) < x) :
    (1+1/x)^2 < 1+(1/10^15 : ℝ) := by
  obtain ⟨hpos,hsmall⟩ := small_inverse_of_large_base hx
  nlinarith only [sq_nonneg ((1/10^16 : ℝ)-1/x), hpos, hsmall,
    mul_self_lt_mul_self hpos.le hsmall]

theorem cubed_step_bound {x : ℝ} (hx : (7*10^16 : ℝ) < x) :
    (1+1/x)^3 < 1+(1/10^14 : ℝ) := by
  obtain ⟨hpos,hsmall⟩ := small_inverse_of_large_base hx
  have hbase : 1+1/x < 1+(1/10^16 : ℝ) := by linarith only [hsmall]
  have hh := pow_lt_pow_left₀ hbase (by linarith : 0 ≤ 1+1/x) (by norm_num : (3 : ℕ) ≠ 0)
  norm_num at hh ⊢
  linarith only [hh]

theorem uniform_power_increment_bounds {x β : ℝ} (hx : (7*10^16 : ℝ) < x)
    (hβ : 2 ≤ β) (hβhi : β ≤ 5/2) :
    β*x^(β-1) < (x+1)^β-x^β ∧
    (x+1)^β-x^β < β*x^(β-1)*(1+(1/10^15 : ℝ)) := by
  have hxpos : 0 < x := by linarith
  have hdpos : 0 < β*x^(β-1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hxpos _)
  constructor
  · have h := power_increment_strict hxpos (by linarith : 1 < β)
    linarith only [h]
  · calc
      _ ≤ β*(x+1)^(β-1) := power_increment_upper hxpos (by linarith)
      _ ≤ β*(x^(β-1)*(1+1/x)^2) := mul_le_mul_of_nonneg_left
        (power_derivative_growth (by linarith) (by linarith) (by linarith)) (by linarith)
      _ = (β*x^(β-1))*(1+1/x)^2 := by ring
      _ < _ := mul_lt_mul_of_pos_left (squared_step_bound hx) hdpos

theorem power_derivative_large {x β : ℝ} (hx : (7*10^16 : ℝ) < x) (hβ : 2 ≤ β) :
    (10^17 : ℝ) < β*x^(β-1) := by
  have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
    (by linarith : (1 : ℝ) ≤ β-1)
  rw [Real.rpow_one] at hh
  nlinarith only [hx,hβ,hh]

theorem uniform_power_interval_width {x β : ℝ} (hx : (7*10^16 : ℝ) < x) (hβ : 2 ≤ β) :
    2 ≤ ((x+1)^β-1)-x^β := by
  have hd := power_derivative_large hx hβ
  have hi := power_increment_strict (by linarith : 0 < x) (by linarith : 1 < β)
  linarith only [hd,hi]

theorem uniform_power_endpoint_ratio {x β : ℝ} (hx : (7*10^16 : ℝ) < x)
    (hβhi : β ≤ 5/2) :
    ((x+1)^β-1)/x^β < 1+(1/10^14 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hXpos := Real.rpow_pos_of_pos hxpos β
  have hid : x+1=x*(1+1/x) := by field_simp
  have hratio : (x+1)^β/x^β=(1+1/x)^β := by
    rw [hid, Real.mul_rpow hxpos.le (by positivity : 0 ≤ 1+1/x)]
    exact mul_div_cancel_left₀ _ hXpos.ne'
  have hm := Real.rpow_le_rpow_of_exponent_le
    (by have := one_div_nonneg.mpr hxpos.le; linarith : 1 ≤ 1+1/x)
    (show β ≤ (3 : ℝ) by linarith)
  calc
    _ < (x+1)^β/x^β := (div_lt_div_iff_of_pos_right hXpos).mpr (by linarith)
    _ = _ := hratio
    _ ≤ (1+1/x)^3 := hm
    _ < _ := (Real.rpow_natCast (1+1/x) 3).trans_lt (cubed_step_bound hx)

theorem power_derivative_reparametrized {x β : ℝ} (hx : 0 ≤ x) (hβ : β ≠ 0) :
    (x^β)^(1-1/β)=x^(β-1) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

theorem log_gt_one_of_four_le {X : ℝ} (hX : 4 ≤ X) : 1 < Real.log X := by
  have htwo := Oppermann.Window2.log_two_bounds.1
  have hfour : Real.log (4 : ℝ)=2*Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have hm := Real.log_le_log (by norm_num : (0 : ℝ)<4) hX
  rw [hfour] at hm
  linarith only [htwo,hm]

theorem log_ratio_of_close_endpoints {X U : ℝ} (hX : 4 ≤ X) (hU : 0 < U)
    (hratio : U/X < 1+(1/10^14 : ℝ)) :
    Real.log U/Real.log X < 1+(1/10^14 : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hlog := log_gt_one_of_four_le hX
  have hdiff := Real.log_le_sub_one_of_pos (div_pos hU hXpos)
  rw [Real.log_div hU.ne' hXpos.ne'] at hdiff
  apply (div_lt_iff₀ (by linarith : 0 < Real.log X)).mpr
  linarith only [hdiff,hratio,hlog]

theorem uniform_power_endpoint_log_ratio {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    Real.log ((x+1)^β-1)/Real.log (x^β) < 1+(1/10^14 : ℝ) := by
  have hlarge := uniform_subcubic_base_lower hx hβhi hX
  have hwidth := uniform_power_interval_width hlarge (by linarith : 2 ≤ β)
  exact log_ratio_of_close_endpoints (by linarith : 4 ≤ x^β)
    (by linarith : 0 < (x+1)^β-1) (uniform_power_endpoint_ratio hlarge hβhi)

end Subcubic
