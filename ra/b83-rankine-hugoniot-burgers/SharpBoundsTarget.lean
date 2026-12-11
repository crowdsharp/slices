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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ra/b83-rankine-hugoniot-burgers/ (exclude .lake/) -/


namespace SharpBounds

/-- Rankine–Hugoniot shock speed for inviscid Burgers' equation: `|(uL^2/2 - uR^2/2)/(uL - uR) - (uL + uR)/2| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ uL uR : ℝ, uL ≠ uR → |(uL ^ 2 / 2 - uR ^ 2 / 2) / (uL - uR) - (uL + uR) / 2| ≤ C

theorem target_bound : target_pred (0) := by
  intro u v h
  have he : (u^2/2-v^2/2)/(u-v) = (u+v)/2 := by
    apply (div_eq_iff (sub_ne_zero.mpr h)).2
    ring
  rw [he,sub_self,abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
