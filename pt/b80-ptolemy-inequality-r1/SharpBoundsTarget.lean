import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pt/b80-ptolemy-inequality-r1/ (exclude .lake/) -/


namespace SharpBounds

/-- Ptolemy's metric inequality on `ℝ`: `|a - c| * |b - d| ≤ C * (|a - b| * |c - d| + |a - d| * |b - c|)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ, |a - c| * |b - d| ≤ C * (|a - b| * |c - d| + |a - d| * |b - c|)

theorem target_bound : target_pred (1) := by
  intro a b c d
  rw [one_mul, ← abs_mul, ← abs_mul, ← abs_mul]
  have h : (a-c)*(b-d) = (a-b)*(c-d) + (a-d)*(b-c) := by ring
  rw [h]
  exact abs_add_le _ _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
