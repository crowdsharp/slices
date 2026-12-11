/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b64-torus-euler-zero/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Euler characteristic of `T^n` (`n ≥ 1`) is zero: `|∑_{k=0}^n (-1)^k * choose n k| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |(∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ))| ≤ C

private theorem alternating_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ)) = 0 := by
  calc
    _ = ((-1 : ℝ) + 1) ^ n := by
      rw [add_pow]
      simp only [one_pow, mul_one]
    _ = 0 := by rw [neg_add_cancel, zero_pow (by omega)]

theorem target_bound : target_pred 0 := by
  intro n hn
  rw [alternating_sum n hn, abs_zero]

#print axioms target_bound

end SharpBounds
