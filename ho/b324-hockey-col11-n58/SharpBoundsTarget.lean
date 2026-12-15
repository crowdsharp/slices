import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b324-hockey-col11-n58/ (exclude .lake/) -/


namespace SharpBounds

/-- Hockey-Stick Column 11 Sum through n = 58 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 11 58, ((Nat.choose k 11) : ℝ))

theorem target_bound : target_pred (1119487075980) := by
  unfold target_pred
  have hbin : Nat.choose 59 12 = 1119487075980 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [← Nat.cast_sum, Nat.sum_Icc_choose, hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
