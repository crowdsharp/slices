import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b315-fuss-cat-8-n44/ (exclude .lake/) -/


namespace SharpBounds

/-- 8-ary Fuss–Catalan C^(8)_44 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (8 * 44) 44) : ℝ) / ((7 * 44 + 1) : ℝ))

theorem target_bound : target_pred (821983532758983348224197373962173912468973938903759600) := by
  unfold target_pred
  have h : Nat.choose (8*44) 44 = 253992911622525854601276988554311738952912947121261716400 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
