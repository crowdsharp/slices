module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/va/b164-vandermonde-sq-rate-n24/ (exclude .lake/) -/


namespace SharpBounds

/-- Squared-Binomial Bit-Rate log₂(C(48,24))/24 (n = 24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (24 + 1), (Nat.choose 24 k) ^ 2 : ℕ) : ℝ) / (24 * Real.log 2)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (18697607149 / 10000000000) := by
  unfold target_pred
  have hc : (∑ k ∈ Finset.range (24 + 1), (Nat.choose 24 k) ^ 2) = 32247603683100 := by
    norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
  rw [hc]
  norm_num only [Nat.cast_ofNat]
  have hlog32247603683100 : Real.log 32247603683100 = (44:ℝ)*Real.log 2 + Real.log (8061900920775/4398046511104:ℝ) := by
    calc Real.log 32247603683100 = Real.log ((2:ℝ)^44 * (8061900920775/4398046511104:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo32247603683100 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3663854409671/12459947431879:ℝ) by norm_num) (by norm_num : (3663854409671/12459947431879:ℝ) < 1) 12
  rw [show (1+(3663854409671/12459947431879:ℝ))/(1-(3663854409671/12459947431879:ℝ)) = (8061900920775/4398046511104:ℝ) by norm_num] at hlo32247603683100
  norm_num [Finset.sum_range_succ] at hlo32247603683100
  have hhi32247603683100 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3663854409671/12459947431879:ℝ) by norm_num) (by norm_num : (3663854409671/12459947431879:ℝ) < 1) 12
  rw [show (1+(3663854409671/12459947431879:ℝ))/(1-(3663854409671/12459947431879:ℝ)) = (8061900920775/4398046511104:ℝ) by norm_num] at hhi32247603683100
  norm_num [Finset.sum_range_succ] at hhi32247603683100
  have hlog2 : Real.log 2 = (1:ℝ)*Real.log 2 + Real.log (1:ℝ) := by
    calc Real.log 2 = Real.log ((2:ℝ)^1 * (1:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hd : 0 < (24:ℝ) * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply (le_div_iff₀ hd).mpr
  rw [hlog32247603683100, hlog2]
  simp only [Real.log_one, add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo32247603683100, hhi32247603683100]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
