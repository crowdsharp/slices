import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b154-super-catalan-m2-n6/ (exclude .lake/) -/


namespace SharpBounds

/-- Gessel Super-Catalan Number S(2, 6) (m = 2, n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (2 * 2) * Nat.factorial (2 * 6)) / (Nat.factorial 2 * Nat.factorial 6 * Nat.factorial (2 + 6)) : ℕ) : ℝ)

theorem target_bound : target_pred (198) := by
  norm_num [target_pred, Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
