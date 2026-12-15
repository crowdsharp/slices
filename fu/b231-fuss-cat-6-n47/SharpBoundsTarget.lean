import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b231-fuss-cat-6-n47/ (exclude .lake/) -/


namespace SharpBounds

/-- 6-ary Fuss–Catalan Number C^(6)_47 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (6 * 47) 47) : ℝ) / ((5 * 47 + 1) : ℝ))

theorem target_bound : target_pred (4087386108432170006539606436124059041415593523930400) := by
  unfold target_pred
  have h : Nat.choose (6*47) 47 = 964623121589992121543347118925277933774080071647574400 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
