import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b317-fuss-cat-10-n24/ (exclude .lake/) -/


namespace SharpBounds

/-- 10-ary Fuss–Catalan C^(10)_24 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (10 * 24) 24) : ℝ) / ((9 * 24 + 1) : ℝ))

theorem target_bound : target_pred (3015204569569307351633955793300) := by
  unfold target_pred
  have h : Nat.choose (10*24) 24 = 654299391596539695304568407146100 := by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
