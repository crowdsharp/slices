import BrunTitchmarsh.RefinedJCountBounds

/-! All-real eta-centered J bounds at wheels 30, 210, 2310 and 30030. -/
namespace BrunTitchmarsh
set_option Elab.async false

theorem jSum_30_eta_error_refined {X : ℝ} (hX : 1 ≤ X) :
    |jSum 30 X-density 30*(Real.log X+selbergEta 30)| ≤
      (4871/1250 : ℝ)/Real.sqrt X := by
  exact jSum_eta_error_of_count (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 6641/6250)
    (fun _ hx => jCount_30_refined_error hx)
    (by norm_num [discrepancyTable_30.1]) (by norm_num [discrepancyTable_30.1]) hX

theorem jSum_210_eta_error_refined {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X-density 210*(Real.log X+selbergEta 210)| ≤
      (4507/1250 : ℝ)/Real.sqrt X := by
  exact jSum_eta_error_of_count (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 98661/100000)
    (fun _ hx => jCount_210_refined_error hx)
    (by norm_num [density_210]) (by norm_num [density_210]) hX

theorem jSum_2310_eta_error_refined {X : ℝ} (hX : 1 ≤ X) :
    |jSum 2310 X-density 2310*(Real.log X+selbergEta 2310)| ≤
      (7007/2000 : ℝ)/Real.sqrt X := by
  exact jSum_eta_error_of_count (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 48071/50000)
    (fun _ hx => jCount_2310_refined_error hx)
    (by norm_num [discrepancyTable_2310.1]) (by norm_num [discrepancyTable_2310.1]) hX

theorem jSum_30030_eta_error_refined {X : ℝ} (hX : 1 ≤ X) :
    |jSum 30030 X-density 30030*(Real.log X+selbergEta 30030)| ≤
      (2146/625 : ℝ)/Real.sqrt X := by
  exact jSum_eta_error_of_count (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 5903/6250)
    (fun _ hx => jCount_30030_refined_error hx)
    (by norm_num [discrepancyTable_30030.1]) (by norm_num [discrepancyTable_30030.1]) hX

/-- The manuscript's previously open wheel-30 entry follows from 3.8968. -/
theorem jSum_30_eta_error_manuscript {X : ℝ} (hX : 1 ≤ X) :
    |jSum 30 X-density 30*(Real.log X+selbergEta 30)| ≤
      (22943/5000 : ℝ)/Real.sqrt X :=
  (jSum_30_eta_error_refined hX).trans
    (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg X))

end BrunTitchmarsh
