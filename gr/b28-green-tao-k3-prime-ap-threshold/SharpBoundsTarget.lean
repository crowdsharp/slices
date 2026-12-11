import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b28-green-tao-k3-prime-ap-threshold/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest upper endpoint `N ≤ C` containing a non-trivial 3-term arithmetic progression of primes
    `a, a + d, a + 2d` (`d ≥ 1`) (`C = 7` exact via `(3, 5, 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧ Nat.Prime a ∧ Nat.Prime (a + d) ∧ Nat.Prime (a + 2 * d) ∧
    ((a + 2 * d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (7) := by
  exact ⟨3, 2, by decide, by norm_num, by norm_num, by norm_num, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
