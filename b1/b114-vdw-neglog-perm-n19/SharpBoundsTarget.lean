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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n19/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(19!/19^{19}) ≤ C (≈ 16.60) (Logarithmic van der Waerden permanent bound at dimension n = 19). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (19 : ℝ) * Real.log (19 : ℝ) - Real.log (Nat.factorial 19 : ℝ) ≤ C

theorem target_bound : target_pred (843 / 50) := by
  unfold target_pred
  have hlog19 : Real.log 19 = (4:ℝ)*Real.log 2 + Real.log (19/16:ℝ) := by
    calc Real.log 19 = Real.log ((2:ℝ)^4 * (19/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo19 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/35:ℝ) by norm_num) (by norm_num : (3/35:ℝ) < 1) 12
  rw [show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at hlo19
  norm_num [Finset.sum_range_succ] at hlo19
  have hhi19 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/35:ℝ) by norm_num) (by norm_num : (3/35:ℝ) < 1) 12
  rw [show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at hhi19
  norm_num [Finset.sum_range_succ] at hhi19
  have hlog121645100408832000 : Real.log 121645100408832000 = (56:ℝ)*Real.log 2 + Real.log (1856156927625/1099511627776:ℝ) := by
    calc Real.log 121645100408832000 = Real.log ((2:ℝ)^56 * (1856156927625/1099511627776:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo121645100408832000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (756645299849/2955668555401:ℝ) by norm_num) (by norm_num : (756645299849/2955668555401:ℝ) < 1) 12
  rw [show (1+(756645299849/2955668555401:ℝ))/(1-(756645299849/2955668555401:ℝ)) = (1856156927625/1099511627776:ℝ) by norm_num] at hlo121645100408832000
  norm_num [Finset.sum_range_succ] at hlo121645100408832000
  have hhi121645100408832000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (756645299849/2955668555401:ℝ) by norm_num) (by norm_num : (756645299849/2955668555401:ℝ) < 1) 12
  rw [show (1+(756645299849/2955668555401:ℝ))/(1-(756645299849/2955668555401:ℝ)) = (1856156927625/1099511627776:ℝ) by norm_num] at hhi121645100408832000
  norm_num [Finset.sum_range_succ] at hhi121645100408832000
  rw [show (Nat.factorial 19 : ℝ) = 121645100408832000 by norm_num [Nat.factorial]]
  rw [hlog19, hlog121645100408832000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo19, hhi19, hlo121645100408832000, hhi121645100408832000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
