import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b159-robbins-stirling-n11/ (exclude .lake/) -/


namespace SharpBounds

/-- Robbins–Stirling Lower Factor e^{1/(12·11+1)} (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.exp (1 / (12 * (11 : ℝ) + 1))

theorem target_bound : target_pred (10075471341224428453025127/10000000000000000000000000) := by
  unfold target_pred
  rw [show (1 : ℝ) / (12 * (11 : ℝ) + 1) = 1 / 133 by norm_num]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := (1 : ℝ) / 133) (by norm_num) 16)
  norm_num [Finset.sum_range_succ,Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
