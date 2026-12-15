import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b348-lah-k2-n33/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(33, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (33 - 1) (2 - 1)) : ℝ) * ((Nat.factorial 33) : ℝ) / ((Nat.factorial 2) : ℝ))

theorem target_bound : target_pred (138933081900990183928291110420480000000) := by
  unfold target_pred
  have hc : Nat.choose (33 - 1) (2 - 1) = 32 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hfac33 : Nat.factorial 33 = 8683317618811886495518194401280000000 := rfl
  have hk : Nat.factorial 2 = 2 := rfl
  rw [hc, hfac33, hk]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
