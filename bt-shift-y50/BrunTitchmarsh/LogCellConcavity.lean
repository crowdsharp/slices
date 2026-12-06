import BrunTitchmarsh.LinearCertificateCell
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The effective denominator shift is concave in log-length once a*y≥b.
This proves the endpoint rule used by the finite bridge. -/
namespace BrunTitchmarsh

noncomputable def effectiveShift (a b y : ℝ) : ℝ := 2 * y / (a * y + b) - Real.log y
noncomputable def logCellShift (a b t : ℝ) : ℝ := 2 * Real.exp t / (a * Real.exp t + b) - t
noncomputable def logCellDeriv (a b t : ℝ) : ℝ :=
  2 * b * Real.exp t / (a * Real.exp t + b)^2 - 1
noncomputable def logCellSecondDeriv (a b t : ℝ) : ℝ :=
  2 * b * Real.exp t * (b - a * Real.exp t) / (a * Real.exp t + b)^3

theorem logCell_denominator_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (t : ℝ) :
    0 < a * Real.exp t + b := add_pos_of_pos_of_nonneg (mul_pos ha (Real.exp_pos t)) hb

theorem hasDerivAt_logCellShift {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    HasDerivAt (logCellShift a b) (logCellDeriv a b t) t := by
  have hn := (logCell_denominator_pos ha hb t).ne'
  have he := Real.hasDerivAt_exp t
  have h := ((he.const_mul 2).div ((he.const_mul a).add_const b) hn).sub (hasDerivAt_id t)
  convert h using 1
  · funext x
    rfl
  · unfold logCellDeriv
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, id_eq]
    field_simp [hn] <;> ring

theorem hasDerivAt_logCellDeriv {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    HasDerivAt (logCellDeriv a b) (logCellSecondDeriv a b t) t := by
  have hn := (logCell_denominator_pos ha hb t).ne'
  have he := Real.hasDerivAt_exp t
  have h := ((he.const_mul (2 * b)).div (((he.const_mul a).add_const b).pow 2)
    (pow_ne_zero _ hn)).sub_const 1
  convert h using 1
  · funext x
    rfl
  · unfold logCellSecondDeriv
    try simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, id_eq]
    field_simp [hn] <;> ring

theorem logCellSecondDeriv_nonpos {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hreg : b ≤ a * Real.exp t) : logCellSecondDeriv a b t ≤ 0 := by
  unfold logCellSecondDeriv
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    (pow_nonneg (logCell_denominator_pos ha hb t).le _)

theorem logCellShift_concave {a b l u : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : 0 < l) (hreg : b ≤ a * l) :
    ConcaveOn ℝ (Set.Icc (Real.log l) (Real.log u)) (logCellShift a b) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := logCellDeriv a b)
    (f'' := logCellSecondDeriv a b) (convex_Icc _ _)
  · intro t ht
    exact (hasDerivAt_logCellShift ha hb).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_logCellShift ha hb).hasDerivWithinAt
  · intro t ht
    exact (hasDerivAt_logCellDeriv ha hb).hasDerivWithinAt
  · intro t ht
    apply logCellSecondDeriv_nonpos ha hb
    have ht' := (interior_subset ht).1
    have he : l ≤ Real.exp t := by
      simpa only [Real.exp_log hl] using Real.exp_le_exp.mpr ht'
    exact hreg.trans (mul_le_mul_of_nonneg_left he ha.le)

theorem effectiveShift_ge_min_endpoints {a b l u y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hl : 0 < l) (hyl : l ≤ y) (hyu : y ≤ u)
    (hreg : b ≤ a * l) :
    min (effectiveShift a b l) (effectiveShift a b u) ≤ effectiveShift a b y := by
  have hy : 0 < y := hl.trans_le hyl
  have hu : 0 < u := hy.trans_le hyu
  have hlu : Real.log l ≤ Real.log u := Real.log_le_log hl (hyl.trans hyu)
  have hc := logCellShift_concave (u := u) ha hb hl hreg
  have hm := hc.ge_on_segment ⟨le_rfl, hlu⟩ ⟨hlu, le_rfl⟩
    (Icc_subset_segment ⟨Real.log_le_log hl hyl, Real.log_le_log hy hyu⟩)
  simpa only [logCellShift, effectiveShift, Real.exp_log hl, Real.exp_log hy,
    Real.exp_log hu] using hm

end BrunTitchmarsh
