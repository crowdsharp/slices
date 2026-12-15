import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b314-fuss-cat-7-n33/ (exclude .lake/) -/


namespace SharpBounds

/-- 7-ary Fuss–Catalan C^(7)_33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (7 * 33) 33) : ℝ) / ((6 * 33 + 1) : ℝ))

theorem target_bound : target_pred (52341998421676653093598547442110906675) := by
  unfold target_pred
  have h : Nat.choose (7*33) 33 = 10416057685913653965626110940980070428325 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
