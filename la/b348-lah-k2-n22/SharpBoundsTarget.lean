import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b348-lah-k2-n22/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(22, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (22 - 1) (2 - 1)) : ℝ) * ((Nat.factorial 22) : ℝ) / ((Nat.factorial 2) : ℝ))

theorem target_bound : target_pred (11802007641664880640000) := by
  unfold target_pred
  have hc : Nat.choose (22 - 1) (2 - 1) = 21 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hfac22 : Nat.factorial 22 = 1124000727777607680000 := rfl
  have hk : Nat.factorial 2 = 2 := rfl
  rw [hc, hfac22, hk]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
