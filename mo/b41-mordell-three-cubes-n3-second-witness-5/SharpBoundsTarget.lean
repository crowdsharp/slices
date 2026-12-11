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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b41-mordell-three-cubes-n3-second-witness-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Box Radius max(|x|,|y|,|z|) ≤ C of a Signed Solution x³ + y³ + z³ = 3 Beyond (1, 1, 1) (`min{max(|x|,|y|,|z|) > 1 : x^3 + y^3 + z^3 = 3} <= C  (10 -> sharp 5 via 4^3 + 4^3 + (-5)^3 = 3)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y z : ℤ, (x ≠ 1 ∨ y ≠ 1 ∨ z ≠ 1) ∧ x ^ 3 + y ^ 3 + z ^ 3 = 3 ∧ (max x.natAbs (max y.natAbs z.natAbs) : ℝ) ≤ C

theorem target_bound : target_pred (5) := by
  exact ⟨4, 4, -5, Or.inl (by decide), by decide, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
