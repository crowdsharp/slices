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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-berend-tassa-n12/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Berend–Tassa Scale ln(12/ln(13)) (n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((12 : ℝ) / Real.log ((12 : ℝ) + 1))

theorem target_bound : target_pred (771483949 / 500000000) := by
  unfold target_pred
  rw [show (12:ℝ) + 1 = 13 by norm_num]
  have hlog13 : Real.log 13 = (3:ℝ)*Real.log 2 + Real.log (13/8:ℝ) := by
    calc Real.log 13 = Real.log ((2:ℝ)^3 * (13/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo13 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hlo13
  norm_num [Finset.sum_range_succ] at hlo13
  have hhi13 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hhi13
  norm_num [Finset.sum_range_succ] at hhi13
  have hlog12000000000 : Real.log 12000000000 = (33:ℝ)*Real.log 2 + Real.log (5859375/4194304:ℝ) := by
    calc Real.log 12000000000 = Real.log ((2:ℝ)^33 * (5859375/4194304:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo12000000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1665071/10053679:ℝ) by norm_num) (by norm_num : (1665071/10053679:ℝ) < 1) 12
  rw [show (1+(1665071/10053679:ℝ))/(1-(1665071/10053679:ℝ)) = (5859375/4194304:ℝ) by norm_num] at hlo12000000000
  norm_num [Finset.sum_range_succ] at hlo12000000000
  have hhi12000000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1665071/10053679:ℝ) by norm_num) (by norm_num : (1665071/10053679:ℝ) < 1) 12
  rw [show (1+(1665071/10053679:ℝ))/(1-(1665071/10053679:ℝ)) = (5859375/4194304:ℝ) by norm_num] at hhi12000000000
  norm_num [Finset.sum_range_succ] at hhi12000000000
  have hlog2564949359 : Real.log 2564949359 = (31:ℝ)*Real.log 2 + Real.log (2564949359/2147483648:ℝ) := by
    calc Real.log 2564949359 = Real.log ((2:ℝ)^31 * (2564949359/2147483648:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2564949359 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (417465711/4712433007:ℝ) by norm_num) (by norm_num : (417465711/4712433007:ℝ) < 1) 12
  rw [show (1+(417465711/4712433007:ℝ))/(1-(417465711/4712433007:ℝ)) = (2564949359/2147483648:ℝ) by norm_num] at hlo2564949359
  norm_num [Finset.sum_range_succ] at hlo2564949359
  have hhi2564949359 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (417465711/4712433007:ℝ) by norm_num) (by norm_num : (417465711/4712433007:ℝ) < 1) 12
  rw [show (1+(417465711/4712433007:ℝ))/(1-(417465711/4712433007:ℝ)) = (2564949359/2147483648:ℝ) by norm_num] at hhi2564949359
  norm_num [Finset.sum_range_succ] at hhi2564949359
  have hlog : Real.log 13 ≤ (2564949359/1000000000:ℝ) := by
    rw [hlog13]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo13, hhi13, hlo12000000000, hhi12000000000, hlo2564949359, hhi2564949359]
  have hpos : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hdiv : (12:ℝ) / (2564949359/1000000000:ℝ) ≤ 12 / Real.log 13 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  refine le_trans ?_ (Real.log_le_log (by norm_num) hdiv)
  rw [show (12:ℝ) / (2564949359/1000000000:ℝ) = (12000000000:ℝ) / 2564949359 by norm_num,
    Real.log_div (by norm_num) (by norm_num), hlog12000000000, hlog2564949359]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo13, hhi13, hlo12000000000, hhi12000000000, hlo2564949359, hhi2564949359]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
