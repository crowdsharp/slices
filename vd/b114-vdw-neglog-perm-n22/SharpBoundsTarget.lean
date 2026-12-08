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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n22/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(22!/22^{22}) ≤ C (≈ 19.53) (Logarithmic van der Waerden permanent bound at dimension n = 22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (22 : ℝ) * Real.log (22 : ℝ) - Real.log (Nat.factorial 22 : ℝ) ≤ C

theorem target_bound : target_pred (1979 / 100) := by
  unfold target_pred
  have hlog22 : Real.log 22 = (4:ℝ)*Real.log 2 + Real.log (11/8:ℝ) := by
    calc Real.log 22 = Real.log ((2:ℝ)^4 * (11/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo22 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hlo22
  norm_num [Finset.sum_range_succ] at hlo22
  have hhi22 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hhi22
  norm_num [Finset.sum_range_succ] at hhi22
  have hlog1124000727777607680000 : Real.log 1124000727777607680000 = (69:ℝ)*Real.log 2 + Real.log (2143861251406875/1125899906842624:ℝ) := by
    calc Real.log 1124000727777607680000 = Real.log ((2:ℝ)^69 * (2143861251406875/1125899906842624:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo1124000727777607680000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1017961344564251/3269761158249499:ℝ) by norm_num) (by norm_num : (1017961344564251/3269761158249499:ℝ) < 1) 12
  rw [show (1+(1017961344564251/3269761158249499:ℝ))/(1-(1017961344564251/3269761158249499:ℝ)) = (2143861251406875/1125899906842624:ℝ) by norm_num] at hlo1124000727777607680000
  norm_num [Finset.sum_range_succ] at hlo1124000727777607680000
  have hhi1124000727777607680000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1017961344564251/3269761158249499:ℝ) by norm_num) (by norm_num : (1017961344564251/3269761158249499:ℝ) < 1) 12
  rw [show (1+(1017961344564251/3269761158249499:ℝ))/(1-(1017961344564251/3269761158249499:ℝ)) = (2143861251406875/1125899906842624:ℝ) by norm_num] at hhi1124000727777607680000
  norm_num [Finset.sum_range_succ] at hhi1124000727777607680000
  rw [show (Nat.factorial 22 : ℝ) = 1124000727777607680000 by norm_num [Nat.factorial]]
  rw [hlog22, hlog1124000727777607680000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo22, hhi22, hlo1124000727777607680000, hhi1124000727777607680000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
