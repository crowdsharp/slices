import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cf/b83-cfl-heat-1d/ (exclude .lake/) -/


namespace SharpBounds

/-- 1D FTCS heat scheme von Neumann stability on `0 ≤ r ≤ 1/2`: `∀ s ∈ [0, 1], |1 - 4*r*s| ≤ 1` (`r_max = 1/2 ≤ C`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, (∀ s : ℝ, 0 ≤ s → s ≤ 1 → |1 - 4 * r * s| ≤ 1) → r ≤ C

theorem target_bound : target_pred (1/2) := by
  intro r h
  have hm := (abs_le.mp (h 1 zero_le_one le_rfl)).1
  linarith only [hm]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
