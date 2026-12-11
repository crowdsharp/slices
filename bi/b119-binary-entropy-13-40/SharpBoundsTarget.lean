module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-13-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(13/40) ≥ C (≈ 0.9097 bits) (Exact Shannon binary entropy at p = 13/40 = 0.325). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((13 : ℝ) / 40) * (Real.log ((13 : ℝ) / 40) / Real.log 2) +
    (((27 : ℝ) / 40) * (Real.log ((27 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (909 / 1000) := by
  unfold target_pred
  have hlog13 : Real.log 13 = (3:ℝ)*Real.log 2 + Real.log (13/8:ℝ) := by
    calc Real.log 13 = Real.log ((2:ℝ)^3 * (13/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo13 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hlo13
  norm_num [Finset.sum_range_succ] at hlo13
  have hhi13 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hhi13
  norm_num [Finset.sum_range_succ] at hhi13
  have hlog27 : Real.log 27 = (4:ℝ)*Real.log 2 + Real.log (27/16:ℝ) := by
    calc Real.log 27 = Real.log ((2:ℝ)^4 * (27/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo27 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (11/43:ℝ) by norm_num) (by norm_num : (11/43:ℝ) < 1) 12
  rw [show (1+(11/43:ℝ))/(1-(11/43:ℝ)) = (27/16:ℝ) by norm_num] at hlo27
  norm_num [Finset.sum_range_succ] at hlo27
  have hhi27 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (11/43:ℝ) by norm_num) (by norm_num : (11/43:ℝ) < 1) 12
  rw [show (1+(11/43:ℝ))/(1-(11/43:ℝ)) = (27/16:ℝ) by norm_num] at hhi27
  norm_num [Finset.sum_range_succ] at hhi27
  have hlog40 : Real.log 40 = (5:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 40 = Real.log ((2:ℝ)^5 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo40 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo40
  norm_num [Finset.sum_range_succ] at hlo40
  have hhi40 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi40
  norm_num [Finset.sum_range_succ] at hhi40
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : -(((13 : ℝ) / 40) * (Real.log ((13 : ℝ) / 40) / Real.log 2) +
      ((27 : ℝ) / 40) * (Real.log ((27 : ℝ) / 40) / Real.log 2)) =
      - (((13 : ℝ) / 40) * (Real.log 13 - Real.log 40) +
         ((27 : ℝ) / 40) * (Real.log 27 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (13 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num), Real.log_div (show (27 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog13, hlog27, hlog40]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo13, hhi13, hlo27, hhi27, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
