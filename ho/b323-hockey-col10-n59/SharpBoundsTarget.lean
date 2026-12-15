import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b323-hockey-col10-n59/ (exclude .lake/) -/


namespace SharpBounds

/-- Hockey-Stick Column 10 Sum through n = 59 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 10 59, ((Nat.choose k 10) : ℝ))

theorem target_bound : target_pred (342700125300) := by
  unfold target_pred
  have hbin : Nat.choose 60 11 = 342700125300 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [← Nat.cast_sum, Nat.sum_Icc_choose, hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
