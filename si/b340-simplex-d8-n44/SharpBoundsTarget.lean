import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b340-simplex-d8-n44/ (exclude .lake/) -/


namespace SharpBounds

/-- 8-Simplex Figurate Number C(44+7, 8) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (44 + 7) 8) : ℝ))

theorem target_bound : target_pred (636763050) := by
  unfold target_pred
  have hbin : Nat.choose 51 8 = 636763050 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
