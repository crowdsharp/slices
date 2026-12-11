/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b40-erdos-straus-p73-min-max-denom-730/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Minimum Largest Denominator z ≤ C Solving 4/73 = 1/x + 1/y + 1/z at First Mordell-Uncovered Prime p = 73 (`min{z : exists 1 <= x <= y <= z, 4/73 = 1/x + 1/y + 1/z} <= C  (1460 -> sharp 730 via 1/20 + 1/292 + 1/730)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = 73 * (y * z + x * z + x * y) ∧ (z : ℝ) ≤ C

theorem target_bound : target_pred 730 := by
  exact ⟨20,292,730,by decide,by decide,by decide,by decide,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
