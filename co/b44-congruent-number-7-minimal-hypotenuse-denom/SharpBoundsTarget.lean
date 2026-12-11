import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b44-congruent-number-7-minimal-hypotenuse-denom/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Common Denominator d ≤ C of a Rational Right Triangle (a/d, b/d, c/d) of Area n = 7 (337 / 60) (`min{d >= 1 : exists a,b,c >= 1, a^2 + b^2 = c^2 and a * b = 14 * d^2} <= C  (120 -> sharp 60)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ d ∈ Finset.Icc 1 120, ∃ a ∈ Finset.Icc 1 400, ∃ b ∈ Finset.Icc 1 400, ∃ c ∈ Finset.Icc 1 400, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 14 * d ^ 2 ∧ ((d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (60) := by
  refine ⟨60, ?_, 175, ?_, 288, ?_, 337, ?_, ?_, ?_, le_rfl⟩ <;>
    norm_num [Finset.mem_Icc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
