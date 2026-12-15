import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b349-lah-k4-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(34, 4) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (34 - 1) (4 - 1)) : ℝ) * ((Nat.factorial 34) : ℝ) / ((Nat.factorial 4) : ℝ))

theorem target_bound : target_pred (67116256315003341352691963925626880000000) := by
  norm_num [target_pred, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
