import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b149-chernoff-kl-8-over-9/ (exclude .lake/) -/


namespace SharpBounds

/-- Chernoff KL Exponent D_KL(8/9 ‖ 1/2) (p = 8/9, q = 1/2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (8 : ℝ) / (9 : ℝ)
  C ≤ p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))

theorem target_bound : target_pred (17215753833/50000000000) := by
  unfold target_pred
  dsimp only
  have hlower := Real.sum_range_le_log_div (x := (7/25:ℝ)) (by norm_num) (by norm_num) 10
  have series_arg_hlower : (1 + (7/25:ℝ)) / (1 - (7/25:ℝ)) = (16/9:ℝ) := by norm_num
  rw [series_arg_hlower] at hlower
  norm_num [Finset.sum_range_succ] at hlower
  have hupper := Real.log_div_le_sum_range_add (x := (7/11:ℝ)) (by norm_num) (by norm_num) 19
  have series_arg_hupper : (1 + (7/11:ℝ)) / (1 - (7/11:ℝ)) = (9/2:ℝ) := by norm_num
  rw [series_arg_hupper] at hupper
  norm_num [Finset.sum_range_succ] at hupper
  have hlog : Real.log (2/9:ℝ) = -Real.log (9/2:ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  norm_num1
  change (17215753833/50000000000:ℝ) ≤ (8/9:ℝ) * Real.log (16/9:ℝ) +
    (1/9:ℝ) * Real.log (2/9:ℝ)
  rw [hlog]
  linarith only [hlower,hupper]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
