import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under no/b67-noether-angular-momentum/ (exclude .lake/) -/


namespace SharpBounds

/-- Zero torque for every central force `|x * (f * y) - y * (f * x)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f x y : ℝ, |x * (f * y) - y * (f * x)| ≤ C

theorem target_bound : target_pred (0) := by
  intro f x y
  have h : x*(f*y)-y*(f*x) = 0 := by ring
  rw [h,abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
