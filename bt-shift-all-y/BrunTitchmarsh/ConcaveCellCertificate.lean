import BrunTitchmarsh.LogCellConcavity

/-! Convert certified endpoint logarithms into a strict bound on a whole cell. -/
namespace BrunTitchmarsh

theorem effectiveShift_gt_of_log_upper {a b y L C : ℝ}
    (hden : 0 < a * y + b) (hlog : Real.log y ≤ L)
    (hnum : (a * y + b) * (L + C) < 2 * y) : C < effectiveShift a b y := by
  have h := (lt_div_iff₀ hden).mpr (show (L + C) * (a * y + b) < 2 * y by nlinarith)
  unfold effectiveShift
  linarith

theorem log_concave_envelope_cell {P y l u a b L₁ L₂ C : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hl : 0 < l) (hyl : l ≤ y) (hyu : y ≤ u)
    (hreg : b ≤ a * l) (hD : 0 < Real.log y + C)
    (hlogl : Real.log l ≤ L₁) (hlogu : Real.log u ≤ L₂)
    (hleft : (a * l + b) * (L₁ + C) < 2 * l)
    (hright : (a * u + b) * (L₂ + C) < 2 * u)
    (hP : P ≤ a * y + b) : P < 2 * y / (Real.log y + C) := by
  have hy : 0 < y := hl.trans_le hyl
  have hu : 0 < u := hy.trans_le hyu
  have hdl : 0 < a * l + b := by positivity
  have hdu : 0 < a * u + b := by positivity
  have hdy : 0 < a * y + b := by positivity
  have hL := effectiveShift_gt_of_log_upper hdl hlogl hleft
  have hR := effectiveShift_gt_of_log_upper hdu hlogu hright
  have hg : C < effectiveShift a b y :=
    (lt_min hL hR).trans_le (effectiveShift_ge_min_endpoints ha hb hl hyl hyu hreg)
  unfold effectiveShift at hg
  have hh : (a * y + b) * (Real.log y + C) < 2 * y := by
    have h := (lt_div_iff₀ hdy).mp (show Real.log y + C < 2 * y / (a * y + b) by linarith)
    nlinarith
  exact hP.trans_lt ((lt_div_iff₀ hD).mpr hh)

end BrunTitchmarsh
