/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b39-chernick-universal-3prime-minimum-1729/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest 3-Prime Chernick Carmichael Number U₃(m) = (6m+1)(12m+1)(18m+1) ≤ C (`min{(6m+1)*(12m+1)*(18m+1) : m >= 1, all three prime} <= C  (m=6 -> 294409; sharp m=1 -> 1729)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (6 * m + 1) ∧ Nat.Prime (12 * m + 1) ∧ Nat.Prime (18 * m + 1) ∧ (((6 * m + 1) * (12 * m + 1) * (18 * m + 1) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred 1729 := by
  refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
