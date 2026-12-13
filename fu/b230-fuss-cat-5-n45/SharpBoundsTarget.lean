import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b230-fuss-cat-5-n45/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-ary Fuss–Catalan Number C^(5)_45 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (5 * 45) 45) : ℝ) / ((4 * 45 + 1) : ℝ))

theorem target_bound : target_pred (2895265057788998776940587780211910815254530960) := by
  unfold target_pred
  have h : Nat.choose (5*45) 45 = 524042975459808778626246388218355857561070103760 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
