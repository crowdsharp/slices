module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n20/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(20!/20^{20}) ≤ C (≈ 17.58) (Logarithmic van der Waerden permanent bound at dimension n = 20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (20 : ℝ) * Real.log (20 : ℝ) - Real.log (Nat.factorial 20 : ℝ) ≤ C

theorem target_bound : target_pred (1783 / 100) := by
  unfold target_pred
  have hlog20 : Real.log 20 = (4:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 20 = Real.log ((2:ℝ)^4 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo20 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo20
  norm_num [Finset.sum_range_succ] at hlo20
  have hhi20 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi20
  norm_num [Finset.sum_range_succ] at hhi20
  have hlog2432902008176640000 : Real.log 2432902008176640000 = (61:ℝ)*Real.log 2 + Real.log (9280784638125/8796093022208:ℝ) := by
    calc Real.log 2432902008176640000 = Real.log ((2:ℝ)^61 * (9280784638125/8796093022208:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2432902008176640000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (484691615917/18076877660333:ℝ) by norm_num) (by norm_num : (484691615917/18076877660333:ℝ) < 1) 12
  rw [show (1+(484691615917/18076877660333:ℝ))/(1-(484691615917/18076877660333:ℝ)) = (9280784638125/8796093022208:ℝ) by norm_num] at hlo2432902008176640000
  norm_num [Finset.sum_range_succ] at hlo2432902008176640000
  have hhi2432902008176640000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (484691615917/18076877660333:ℝ) by norm_num) (by norm_num : (484691615917/18076877660333:ℝ) < 1) 12
  rw [show (1+(484691615917/18076877660333:ℝ))/(1-(484691615917/18076877660333:ℝ)) = (9280784638125/8796093022208:ℝ) by norm_num] at hhi2432902008176640000
  norm_num [Finset.sum_range_succ] at hhi2432902008176640000
  rw [show (Nat.factorial 20 : ℝ) = 2432902008176640000 by norm_num [Nat.factorial]]
  rw [hlog20, hlog2432902008176640000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo20, hhi20, hlo2432902008176640000, hhi2432902008176640000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
