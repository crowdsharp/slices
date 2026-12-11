import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.Int.Interval

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b31-sums-three-cubes-33-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Booker (2019) certified integer witness `x³ + y³ + z³ = 33` (`C = 33` exact). -/
def target_pred (C : ℝ) : Prop :=
  C = 33 ∧ ∃ x y z : ℤ, (x : ℝ) ^ 3 + (y : ℝ) ^ 3 + (z : ℝ) ^ 3 = C ∧ x ^ 3 + y ^ 3 + z ^ 3 = 33

theorem target_bound : target_pred (33) := by
  refine ⟨rfl, 8866128975287528, -8778405442862239, -2736111468807040, ?_, ?_⟩
  · norm_num
  · decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
