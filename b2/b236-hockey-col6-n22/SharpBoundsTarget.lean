/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b236-hockey-col6-n22/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Hockey-Stick Column 6 Sum through n = 22 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 6 22, ((Nat.choose k 6) : ℝ))

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 6 n, ((Nat.choose k 6) : ℝ)) = ((Nat.choose (n + 1) 7) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 6

theorem target_bound : target_pred 245157 := by
  unfold target_pred
  rw [column_sum]
  have h : Nat.choose (22 + 1) 7 = 245157 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
