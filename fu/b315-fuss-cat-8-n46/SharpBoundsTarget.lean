import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b315-fuss-cat-8-n46/ (exclude .lake/) -/


namespace SharpBounds

/-- 8-ary Fuss–Catalan C^(8)_46 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (8 * 46) 46) : ℝ) / ((7 * 46 + 1) : ℝ))

theorem target_bound : target_pred (319205324688961719346381479542029639162419832257875316840) := by
  unfold target_pred
  have h : Nat.choose (8*46) 46 = 103103319874534635348881217892075573449461605819293727339320 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
