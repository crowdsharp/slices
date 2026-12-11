/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-binomial-mean-half/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Normalized Expected Subset Size of Uniform Random Subset of [n] (Exact C = 1/2) (`w7-binomial-mean-half`):
    Every uniform random subset of [n] has exact expected size (1/2) n. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / 2 ∧ ∀ (n : ℕ), 1 ≤ n → C * (n : ℝ) * (2 : ℝ) ^ n ≤ ((Finset.range (n + 1)).sum (fun k => k * Nat.choose n k) : ℝ)

theorem target_bound : target_pred (1 / 2) := by
  refine ⟨le_rfl, ?_⟩
  intro n hn
  have he : n - 1 + 1 = n := by omega
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sum_range_mul_choose n)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h]
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, he]
  apply le_of_eq
  rw [hp]
  ring

#print axioms target_bound

end SharpBounds
