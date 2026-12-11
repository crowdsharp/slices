import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cr/b76-crossing-number-k5/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler planar excess for `K₅`: `Nat.choose 5 2 - (3 * 5 - 6) = 1 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 5
  C ≤ ((Nat.choose n 2 - (3 * n - 6) : ℕ) : ℝ)

theorem target_bound : target_pred (1) := by
  have h : (1:ℕ) ≤ Nat.choose 5 2-(3*5-6) := by decide
  change (1:ℝ) ≤ ((Nat.choose 5 2-(3*5-6):ℕ):ℝ)
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
