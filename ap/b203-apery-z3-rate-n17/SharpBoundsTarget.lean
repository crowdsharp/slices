import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ap/b203-apery-z3-rate-n17/ (exclude .lake/) -/


namespace SharpBounds

/-- Apéry ζ(3) Bit-Rate log₂(A_17)/17 (n = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (17 + 1), (Nat.choose 17 k) ^ 2 * (Nat.choose (17 + k) k) ^ 2 : ℕ) : ℝ) / (17 * Real.log 2)

theorem target_bound : target_pred (918997417493/200000000000) := by
  unfold target_pred
  have hA : (∑ k ∈ Finset.range (17+1), (Nat.choose 17 k)^2*(Nat.choose (17+k) k)^2) = 327259338516161442321485 := by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  rw [hA]
  have h0 : (0:ℝ) ≤ 25027883612504148644941/629490793419818735998029 := by norm_num
  have h1 : (25027883612504148644941/629490793419818735998029 : ℝ) < 1 := by norm_num
  have hh := Real.sum_range_le_log_div h0 h1 11
  have he : (1+(25027883612504148644941/629490793419818735998029:ℝ))/(1-(25027883612504148644941/629490793419818735998029:ℝ)) = (327259338516161442321485:ℝ)/2^(78:ℕ) := by norm_num
  rw [he,Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  have hlo : (27072519936659/500000000000:ℝ) ≤ Real.log 327259338516161442321485 := by linarith only [hh,Real.log_two_gt_d9]
  change (918997417493/200000000000:ℝ) ≤ Real.log 327259338516161442321485 / (17*Real.log 2)
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).2
  linarith only [hlo,Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
