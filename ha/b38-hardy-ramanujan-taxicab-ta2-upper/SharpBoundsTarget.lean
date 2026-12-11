import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b38-hardy-ramanujan-taxicab-ta2-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Hardy–Ramanujan Taxicab Constant Ta(2) ≤ C (Smallest 2-Way Sum of Two Positive Cubes) (`min{N : exists 1<=a1<a2, a1<=b1, a2<=b2, a1^3+b1^3 = a2^3+b2^3 = N} <= C  (4104 -> sharp 1729)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a1 b1 a2 b2 N : ℕ, 1 ≤ a1 ∧ a1 ≤ b1 ∧ 1 ≤ a2 ∧ a2 ≤ b2 ∧ a1 < a2 ∧ a1 ^ 3 + b1 ^ 3 = N ∧ a2 ^ 3 + b2 ^ 3 = N ∧ (N : ℝ) ≤ C

theorem target_bound : target_pred (1729) := by
  exact ⟨1, 12, 9, 10, 1729, by decide, by decide, by decide, by decide, by decide, rfl, rfl, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
