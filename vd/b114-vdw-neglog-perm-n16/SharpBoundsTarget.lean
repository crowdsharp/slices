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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n16/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(16!/16^{16}) ≤ C (≈ 13.69) (Logarithmic van der Waerden permanent bound at dimension n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (16 : ℝ) * Real.log (16 : ℝ) - Real.log (Nat.factorial 16 : ℝ) ≤ C

theorem target_bound : target_pred (1369 / 100) := by
  unfold target_pred
  have hlog16 : Real.log 16 = (4:ℝ)*Real.log 2 + Real.log (1:ℝ) := by
    calc Real.log 16 = Real.log ((2:ℝ)^4 * (1:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlog20922789888000 : Real.log 20922789888000 = (44:ℝ)*Real.log 2 + Real.log (638512875/536870912:ℝ) := by
    calc Real.log 20922789888000 = Real.log ((2:ℝ)^44 * (638512875/536870912:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo20922789888000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (101641963/1175383787:ℝ) by norm_num) (by norm_num : (101641963/1175383787:ℝ) < 1) 12
  rw [show (1+(101641963/1175383787:ℝ))/(1-(101641963/1175383787:ℝ)) = (638512875/536870912:ℝ) by norm_num] at hlo20922789888000
  norm_num [Finset.sum_range_succ] at hlo20922789888000
  have hhi20922789888000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (101641963/1175383787:ℝ) by norm_num) (by norm_num : (101641963/1175383787:ℝ) < 1) 12
  rw [show (1+(101641963/1175383787:ℝ))/(1-(101641963/1175383787:ℝ)) = (638512875/536870912:ℝ) by norm_num] at hhi20922789888000
  norm_num [Finset.sum_range_succ] at hhi20922789888000
  rw [show (Nat.factorial 16 : ℝ) = 20922789888000 by norm_num [Nat.factorial]]
  rw [hlog16, hlog20922789888000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo20922789888000, hhi20922789888000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
