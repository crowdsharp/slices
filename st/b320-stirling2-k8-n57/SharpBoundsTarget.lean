import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under st/b320-stirling2-k8-n57/ (exclude .lake/) -/


namespace SharpBounds

/-- Stirling Number S(57, 8) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 8) : ℝ) * ∑ j ∈ Finset.range (8 + 1), ((-1 : ℝ) ^ (8 - j)) * ((Nat.choose 8 j) : ℝ) * ((j : ℝ) ^ 57))

theorem target_bound : target_pred (73941289235341072031424593672765857563783056388) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
