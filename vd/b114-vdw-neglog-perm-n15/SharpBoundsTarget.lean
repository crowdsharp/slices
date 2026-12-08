module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n15/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(15!/15^{15}) ≤ C (≈ 12.72) (Logarithmic van der Waerden permanent bound at dimension n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (15 : ℝ) * Real.log (15 : ℝ) - Real.log (Nat.factorial 15 : ℝ) ≤ C

theorem target_bound : target_pred (1273 / 100) := by
  unfold target_pred
  have hlog15 : Real.log 15 = (3:ℝ)*Real.log 2 + Real.log (15/8:ℝ) := by
    calc Real.log 15 = Real.log ((2:ℝ)^3 * (15/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo15 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hlo15
  norm_num [Finset.sum_range_succ] at hlo15
  have hhi15 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hhi15
  norm_num [Finset.sum_range_succ] at hhi15
  have hlog1307674368000 : Real.log 1307674368000 = (40:ℝ)*Real.log 2 + Real.log (638512875/536870912:ℝ) := by
    calc Real.log 1307674368000 = Real.log ((2:ℝ)^40 * (638512875/536870912:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo1307674368000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (101641963/1175383787:ℝ) by norm_num) (by norm_num : (101641963/1175383787:ℝ) < 1) 12
  rw [show (1+(101641963/1175383787:ℝ))/(1-(101641963/1175383787:ℝ)) = (638512875/536870912:ℝ) by norm_num] at hlo1307674368000
  norm_num [Finset.sum_range_succ] at hlo1307674368000
  have hhi1307674368000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (101641963/1175383787:ℝ) by norm_num) (by norm_num : (101641963/1175383787:ℝ) < 1) 12
  rw [show (1+(101641963/1175383787:ℝ))/(1-(101641963/1175383787:ℝ)) = (638512875/536870912:ℝ) by norm_num] at hhi1307674368000
  norm_num [Finset.sum_range_succ] at hhi1307674368000
  rw [show (Nat.factorial 15 : ℝ) = 1307674368000 by norm_num [Nat.factorial]]
  rw [hlog15, hlog1307674368000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo15, hhi15, hlo1307674368000, hhi1307674368000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
