import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b154-super-catalan-m1-n5/ (exclude .lake/) -/


namespace SharpBounds

/-- Gessel Super-Catalan Number S(1, 5) (m = 1, n = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (2 * 1) * Nat.factorial (2 * 5)) / (Nat.factorial 1 * Nat.factorial 5 * Nat.factorial (1 + 5)) : ℕ) : ℝ)

theorem target_bound : target_pred (84) := by
  norm_num [target_pred, Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
