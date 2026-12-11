/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-central-binomial-sq-ratio/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Ratio of Squared Pascal Row Sum to Central Binomial C(2n, n) (Exact C = 1) (`w7-central-binomial-sq-ratio`):
    Exact ratio C = 1 for every n ∈ ℕ. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 ∧ ∀ (n : ℕ), C * (Nat.choose (2 * n) n : ℝ) ≤ ((Finset.range (n + 1)).sum (fun k => (Nat.choose n k) ^ 2) : ℝ)

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, ?_⟩
  intro n
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sum_range_choose_sq n)
  push_cast at h ⊢
  rw [one_mul]
  exact le_of_eq (by simpa only [Nat.cast_sum] using h.symm)

#print axioms target_bound

end SharpBounds
