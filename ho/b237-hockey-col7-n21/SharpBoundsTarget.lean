/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b237-hockey-col7-n21/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Hockey-Stick Column 7 Sum through n = 21 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 7 21, ((Nat.choose k 7) : ℝ))

private theorem column_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 7 n, ((Nat.choose k 7) : ℝ)) = ((Nat.choose (n + 1) 8) : ℝ) := by
  exact_mod_cast Nat.sum_Icc_choose n 7

theorem target_bound : target_pred 319770 := by
  unfold target_pred
  rw [column_sum]
  have h : Nat.choose (21 + 1) 8 = 319770 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
