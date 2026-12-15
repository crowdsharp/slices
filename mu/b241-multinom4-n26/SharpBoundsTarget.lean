import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b241-multinom4-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 4-Multinomial (4·26)! / (26!)⁴ -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (4 * 26)) : ℝ) / (((Nat.factorial 26) : ℝ) ^ 4))

theorem target_bound : target_pred (389331602233229211152865128034053756179105777680467882942976) := by
  unfold target_pred
  norm_num [Nat.factorial_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
