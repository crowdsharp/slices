import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b317-fuss-cat-10-n45/ (exclude .lake/) -/


namespace SharpBounds

/-- 10-ary Fuss–Catalan C^(10)_45 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (10 * 45) 45) : ℝ) / ((9 * 45 + 1) : ℝ))

theorem target_bound : target_pred (524356946558619558778414441378506003109297206367812808090480) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
