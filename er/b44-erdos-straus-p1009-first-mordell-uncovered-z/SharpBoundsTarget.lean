import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b44-erdos-straus-p1009-first-mordell-uncovered-z/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Largest Denominator z ≤ C Solving 4/1009 = 1/x + 1/y + 1/z at First Mordell-Uncovered Prime 1009 (`min{z : 1 <= x <= y <= z, 4*x*y*z = 1009*(x*y + x*z + y*z)} <= C  (100000 -> sharp 52468)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x ∈ Finset.Icc 1 60000, ∃ y ∈ Finset.Icc x 60000, ∃ z ∈ Finset.Icc y 60000, 4 * x * y * z = 1009 * (x * y + x * z + y * z) ∧ ((z : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (52468) := by
  exact ⟨260, by exact Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, 10090, by exact Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, 52468, by exact Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
