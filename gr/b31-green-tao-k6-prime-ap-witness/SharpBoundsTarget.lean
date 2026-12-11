import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b31-green-tao-k6-prime-ap-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal last term `a + 5d ≤ C` of a 6-term arithmetic progression of primes (`C = 157` exact via `7 + 30·j`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a d : ℕ, 1 ≤ d ∧ ((a + 5 * d : ℕ) : ℝ) ≤ C ∧ ∀ j < 6, Nat.Prime (a + j * d)

theorem target_bound : target_pred (157) := by
  refine ⟨7, 30, by decide, le_rfl, ?_⟩
  intro j hj
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
