/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-hockey-stick-ratio-one/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Hockey-Stick Sum-to-Binomial Ratio (∑_{k=0}^n C(k, r) / C(n+1, r+1) = C = 1) (`w6-hockey-stick-ratio-one`):
    Exact ratio 1 equating every Pascal diagonal sum to its single hockey-stick binomial coefficient. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n r : ℕ, r ≤ n →
    C * (Nat.choose (n + 1) (r + 1) : ℝ) ≤ (∑ k ∈ Finset.range (n + 1), (Nat.choose k r : ℝ))

private theorem hockey_stick (n r : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Nat.choose k r) = Nat.choose (n + 1) (r + 1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    cases r <;> simp [Nat.choose_succ_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n r hn
  have h := congrArg (fun x : ℕ => (x : ℝ)) (hockey_stick n r)
  rw [Nat.cast_sum] at h
  rw [one_mul, h]

#print axioms target_bound

end SharpBounds
