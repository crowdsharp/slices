/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b34-champernowne-base10-block-len2-pos/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Exact Decimal Digit Position Where All 100 Two-Digit Blocks 00..99 Have Appeared in Champernowne's C₁₀ (`Total digits in 1..99 concatenated in base 10 = 9*1 + 90*2 = C = 189`). -/
def target_pred (C : ℝ) : Prop :=
  ((Finset.Icc 1 99).sum (fun n => (Nat.digits 10 n).length) : ℝ) = C

private theorem digitLength :
    (∑ n ∈ Finset.Icc 1 99, (Nat.digits 10 n).length) = 189 := by
  decide +kernel

theorem target_bound : target_pred 189 := by
  unfold target_pred
  rw [← Nat.cast_sum, digitLength]
  norm_num

#print axioms target_bound

end SharpBounds
