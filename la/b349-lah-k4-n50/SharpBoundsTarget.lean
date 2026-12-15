import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b349-lah-k4-n50/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(50, 4) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (50 - 1) (4 - 1)) : ℝ) * ((Nat.factorial 50) : ℝ) / ((Nat.factorial 4) : ℝ))

theorem target_bound : target_pred (23347885547848636544813278868815720882867236177772019712000000000000) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
