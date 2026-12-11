/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sq/b32-squarefree-count-le-100-exact-61/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified lower bound `C` on the count of squarefree integers in `[1, 100]` (`C = 61` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter Squarefree).card : ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred 61 := by
  have h : ((Finset.Icc 1 100).filter Squarefree).card = 61 := by decide +kernel
  simp [target_pred, h]

#print axioms target_bound

end SharpBounds
