import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b149-chernoff-kl-5-over-12/ (exclude .lake/) -/


namespace SharpBounds

/-- Chernoff KL Exponent D_KL(5/12 ‖ 1/2) (p = 5/12, q = 1/2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (5 : ℝ) / (12 : ℝ)
  C ≤ p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))

theorem target_bound : target_pred (43605983/3125000000) := by
  unfold target_pred
  dsimp only
  rw [add_comm]
  norm_num1
  have hlower := Real.sum_range_le_log_div (x := (1/13:ℝ)) (by norm_num) (by norm_num) 10
  have series_arg_hlower : (1 + (1/13:ℝ)) / (1 - (1/13:ℝ)) = (7/6:ℝ) := by norm_num
  rw [series_arg_hlower] at hlower
  norm_num [Finset.sum_range_succ] at hlower
  have hupper := Real.log_div_le_sum_range_add (x := (1/11:ℝ)) (by norm_num) (by norm_num) 10
  have series_arg_hupper : (1 + (1/11:ℝ)) / (1 - (1/11:ℝ)) = (6/5:ℝ) := by norm_num
  rw [series_arg_hupper] at hupper
  norm_num [Finset.sum_range_succ] at hupper
  have hlog : Real.log (5/6:ℝ) = -Real.log (6/5:ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  change (43605983/3125000000:ℝ) ≤ (7/12:ℝ) * Real.log (7/6:ℝ) +
    (5/12:ℝ) * Real.log (5/6:ℝ)
  rw [hlog]
  linarith only [hlower,hupper]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
