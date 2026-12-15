import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cy/b73-cycle-space-nullity-k4/ (exclude .lake/) -/


namespace SharpBounds

/-- Cyclomatic number / cycle-space dimension of `K_4`: `choose 4 2 - 4 + 1 ≥ C` (`C = 3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let V : ℕ := 4
  C ≤ (Nat.choose V 2 : ℝ) - (V : ℝ) + 1

theorem target_bound : target_pred (3) := by
  norm_num [target_pred, Nat.choose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
