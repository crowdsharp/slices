import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b231-fuss-cat-6-n40/ (exclude .lake/) -/


namespace SharpBounds

/-- 6-ary Fuss–Catalan Number C^(6)_40 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (6 * 40) 40) : ℝ) / ((5 * 40 + 1) : ℝ))

theorem target_bound : target_pred (31451324540129797636273411470174386221837694) := by
  unfold target_pred
  have h : Nat.choose (6*40) 40 = 6321716232566089324890955705505051630589376494 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
