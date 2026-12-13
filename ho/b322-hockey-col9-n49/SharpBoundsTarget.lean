import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b322-hockey-col9-n49/ (exclude .lake/) -/


namespace SharpBounds

/-- Hockey-Stick Column 9 Sum through n = 49 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 9 49, ((Nat.choose k 9) : ℝ))

theorem target_bound : target_pred (10272278170) := by
  unfold target_pred
  have hbin : Nat.choose 50 10 = 10272278170 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [← Nat.cast_sum, Nat.sum_Icc_choose, hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
