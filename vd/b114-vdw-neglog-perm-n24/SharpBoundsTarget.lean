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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n24/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(24!/24^{24}) ≤ C (≈ 21.49) (Logarithmic van der Waerden permanent bound at dimension n = 24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (24 : ℝ) * Real.log (24 : ℝ) - Real.log (Nat.factorial 24 : ℝ) ≤ C

theorem target_bound : target_pred (1087 / 50) := by
  unfold target_pred
  have hlog24 : Real.log 24 = (4:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 24 = Real.log ((2:ℝ)^4 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo24 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo24
  norm_num [Finset.sum_range_succ] at hlo24
  have hhi24 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi24
  norm_num [Finset.sum_range_succ] at hhi24
  have hlog620448401733239439360000 : Real.log 620448401733239439360000 = (79:ℝ)*Real.log 2 + Real.log (147926426347074375/144115188075855872:ℝ) := by
    calc Real.log 620448401733239439360000 = Real.log ((2:ℝ)^79 * (147926426347074375/144115188075855872:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo620448401733239439360000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3811238271218503/292041614422930247:ℝ) by norm_num) (by norm_num : (3811238271218503/292041614422930247:ℝ) < 1) 12
  rw [show (1+(3811238271218503/292041614422930247:ℝ))/(1-(3811238271218503/292041614422930247:ℝ)) = (147926426347074375/144115188075855872:ℝ) by norm_num] at hlo620448401733239439360000
  norm_num [Finset.sum_range_succ] at hlo620448401733239439360000
  have hhi620448401733239439360000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3811238271218503/292041614422930247:ℝ) by norm_num) (by norm_num : (3811238271218503/292041614422930247:ℝ) < 1) 12
  rw [show (1+(3811238271218503/292041614422930247:ℝ))/(1-(3811238271218503/292041614422930247:ℝ)) = (147926426347074375/144115188075855872:ℝ) by norm_num] at hhi620448401733239439360000
  norm_num [Finset.sum_range_succ] at hhi620448401733239439360000
  rw [show (Nat.factorial 24 : ℝ) = 620448401733239439360000 by norm_num [Nat.factorial]]
  rw [hlog24, hlog620448401733239439360000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo24, hhi24, hlo620448401733239439360000, hhi620448401733239439360000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
