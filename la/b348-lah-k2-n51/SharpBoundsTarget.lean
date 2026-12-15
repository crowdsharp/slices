import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b348-lah-k2-n51/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(51, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (51 - 1) (2 - 1)) : ℝ) * ((Nat.factorial 51) : ℝ) / ((Nat.factorial 2) : ℝ))

theorem target_bound : target_pred (38777968832184557005606075411732580276581493000424652800000000000000) := by
  unfold target_pred
  norm_num [Nat.choose_one_right, Nat.factorial_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
