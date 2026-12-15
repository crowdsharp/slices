import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b231-fuss-cat-6-n36/ (exclude .lake/) -/


namespace SharpBounds

/-- 6-ary Fuss–Catalan Number C^(6)_36 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (6 * 36) 36) : ℝ) / ((5 * 36 + 1) : ℝ))

theorem target_bound : target_pred (740800676438820410243097791557614199164) := by
  unfold target_pred
  have h : Nat.choose (6*36) 36 = 134084922435426494254000700271928170048684 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
