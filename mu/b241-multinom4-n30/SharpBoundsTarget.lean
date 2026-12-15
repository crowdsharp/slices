import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b241-multinom4-n30/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 4-Multinomial (4·30)! / (30!)⁴ -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (4 * 30)) : ℝ) / (((Nat.factorial 30) : ℝ) ^ 4))

theorem target_bound : target_pred (1351305509675462567298580067504357834633146991896278787780793878573056) := by
  unfold target_pred
  norm_num [Nat.factorial_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
