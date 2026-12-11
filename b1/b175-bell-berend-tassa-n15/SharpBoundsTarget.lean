module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-berend-tassa-n15/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Berend–Tassa Scale ln(15/ln(16)) (n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((15 : ℝ) / Real.log ((15 : ℝ) + 1))

theorem target_bound : target_pred (211033593 / 125000000) := by
  unfold target_pred
  rw [show (15:ℝ) + 1 = 16 by norm_num]
  have hlog16 : Real.log 16 = (4:ℝ)*Real.log 2 + Real.log (1:ℝ) := by
    calc Real.log 16 = Real.log ((2:ℝ)^4 * (1:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlog3750000000 : Real.log 3750000000 = (31:ℝ)*Real.log 2 + Real.log (29296875/16777216:ℝ) := by
    calc Real.log 3750000000 = Real.log ((2:ℝ)^31 * (29296875/16777216:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo3750000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (12519659/46074091:ℝ) by norm_num) (by norm_num : (12519659/46074091:ℝ) < 1) 12
  rw [show (1+(12519659/46074091:ℝ))/(1-(12519659/46074091:ℝ)) = (29296875/16777216:ℝ) by norm_num] at hlo3750000000
  norm_num [Finset.sum_range_succ] at hlo3750000000
  have hhi3750000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (12519659/46074091:ℝ) by norm_num) (by norm_num : (12519659/46074091:ℝ) < 1) 12
  rw [show (1+(12519659/46074091:ℝ))/(1-(12519659/46074091:ℝ)) = (29296875/16777216:ℝ) by norm_num] at hhi3750000000
  norm_num [Finset.sum_range_succ] at hhi3750000000
  have hlog693147181 : Real.log 693147181 = (29:ℝ)*Real.log 2 + Real.log (693147181/536870912:ℝ) := by
    calc Real.log 693147181 = Real.log ((2:ℝ)^29 * (693147181/536870912:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo693147181 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (156276269/1230018093:ℝ) by norm_num) (by norm_num : (156276269/1230018093:ℝ) < 1) 12
  rw [show (1+(156276269/1230018093:ℝ))/(1-(156276269/1230018093:ℝ)) = (693147181/536870912:ℝ) by norm_num] at hlo693147181
  norm_num [Finset.sum_range_succ] at hlo693147181
  have hhi693147181 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (156276269/1230018093:ℝ) by norm_num) (by norm_num : (156276269/1230018093:ℝ) < 1) 12
  rw [show (1+(156276269/1230018093:ℝ))/(1-(156276269/1230018093:ℝ)) = (693147181/536870912:ℝ) by norm_num] at hhi693147181
  norm_num [Finset.sum_range_succ] at hhi693147181
  have hlog : Real.log 16 ≤ (693147181/250000000:ℝ) := by
    rw [hlog16]
    simp only [Real.log_one, add_zero]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo3750000000, hhi3750000000, hlo693147181, hhi693147181]
  have hpos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hdiv : (15:ℝ) / (693147181/250000000:ℝ) ≤ 15 / Real.log 16 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  refine le_trans ?_ (Real.log_le_log (by norm_num) hdiv)
  rw [show (15:ℝ) / (693147181/250000000:ℝ) = (3750000000:ℝ) / 693147181 by norm_num,
    Real.log_div (by norm_num) (by norm_num), hlog3750000000, hlog693147181]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo3750000000, hhi3750000000, hlo693147181, hhi693147181]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
